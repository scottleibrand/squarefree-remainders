"""Verify 7 h charging exclusions using exact integer arithmetic."""

import json
import runpy
from bisect import bisect_left
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "charging" / "check.py"
MODEL = runpy.run_path(str(SOURCE))


def trips(family, shifts):
    if family not in ("table", "code"):
        raise ValueError("Unknown base timetable")
    if len(shifts) != 8 or not all(
        type(z) is int and z in (-10, -5, 0, 5, 10) for z in shifts
    ):
        raise ValueError("Unexpected shift")
    service = MODEL["departures"](MODEL["LINES"][family], shifts)
    return sorted((s, e - s, name) for name, times in service.items() for s, e in times)


def best_route(jobs, prices):
    """Exact weighted one-bus optimum, allowing an empty schedule."""
    n = len(jobs)
    starts = [s for s, _, _ in jobs] + [2200]
    # Values use a battery measured in thirds of a driving minute.
    full = 1260
    dp = [None] * n + [[0] * (full + 1)]
    for j in range(n - 1, -1, -1):
        s, d, _ = jobs[j]
        k = bisect_left(starts, s + d)
        cost = 3 * d
        wait = 7 * (starts[j + 1] - s)
        recharge = 7 * (starts[k] - s - d)
        # Skip j. A vehicle can top up as far as full before the next decision.
        nxt = dp[j + 1]
        gain = min(full, wait)
        row = nxt[gain:] + [nxt[-1]] * gain
        # Take j if energy allows. Skip every overlapping job and recharge
        # up to the next possible departure. Names do not affect feasibility.
        future = dp[k]
        value = prices[j]
        fill = min(recharge, full)
        for c in range(cost, full + 1):
            alt = value + future[min(full, c - cost + fill)]
            row[c] = max(row[c], alt)
        dp[j] = row
    return dp[0][full]


def checkproof(proof, *, tight=False):
    """Reject malformed records or insufficient bounds. Return the covered key."""
    family = proof["family"]
    shifts = proof["shifts"]
    jobs = trips(family, shifts)
    prices = proof["prices"]
    if len(prices) != len(jobs) or not all(type(x) is int and x >= 0 for x in prices):
        raise ValueError("Invalid trip prices")
    cap = best_route(jobs, prices)
    total = sum(prices)
    if cap != proof["maximum"] or total != proof["sum"] or cap <= 0:
        raise ValueError("Price summary failed")
    valid = total == 21 * cap if tight else total > 21 * cap
    if not valid:
        raise ValueError("Price certificate failed")
    return family, tuple(shifts)


def certified(path=HERE / "prices.json"):
    result = set()
    for proof in json.loads(Path(path).read_text()):
        key = checkproof(proof)
        if key in result:
            raise ValueError("Duplicate timetable")
        result.add(key)
    return result


def checkmix(proof, translation=0):
    """A fractional cover of weight <= 21 precludes every additive exclusion."""
    family = proof["family"]
    shifts = [z + translation for z in proof["shifts"]]
    jobs = trips(family, shifts)
    scale = proof["scale"]
    if type(scale) is not int or scale <= 0:
        raise ValueError("Invalid unit")
    coverage = [0] * len(jobs)
    total = 0
    for weight, path in proof["routes"]:
        if type(weight) is not int or weight <= 0:
            raise ValueError("Invalid weight")
        end = 0
        energy = 1260
        total += weight
        for j in path:
            if type(j) is not int or not 0 <= j < len(jobs):
                raise ValueError("Invalid trip index")
            s, d, _ = jobs[j]
            if s < end:
                raise ValueError("Overlapping trips")
            energy = min(1260, energy + 7 * (s - end)) - 3 * d
            if energy < 0:
                raise ValueError("Battery would be negative")
            end = s + d
            coverage[j] += weight
    if min(coverage) < scale or total > 21 * scale:
        raise ValueError("Insufficient fractional cover")
    return family, tuple(shifts)


def mixtures(path=HERE / "mixtures.json"):
    result = set()
    for proof in json.loads(Path(path).read_text()):
        key = checkmix(proof)
        if key in result:
            raise ValueError("Duplicate mixture")
        result.add(key)
    return result


def verify_ties(path=HERE / "tight.json"):
    """Matching lower prices and upper mixtures give the exact fractional optimum."""
    plans = mixtures()
    result = set()
    for proof in json.loads(Path(path).read_text()):
        key = checkproof(proof, tight=True)
        if key not in plans or key in result:
            raise ValueError("Missing or duplicate mixture match")
        result.add(key)
    return result


def verify_branches(path=HERE / "branches.json"):
    """Check one triple inequality and both sides of one pair split."""
    key = ("table", (10, 10, 10, 10, 0, 0, -5, -5))
    group = (233, 249, 259)
    original = next(
        p
        for p in json.loads((HERE / "mixtures.json").read_text())
        if (p["family"], tuple(p["shifts"])) == key
    )
    load = sum(
        w for w, jobs in original["routes"] if len(set(jobs).intersection(group)) >= 2
    )
    if load <= original["scale"]:
        raise ValueError("Original mixture does not violate the triple cut")
    expected = {"triple": group, "same": group[::2], "different": group[::2]}
    for proof in json.loads(Path(path).read_text()):
        if checkmix(proof) != key:
            raise ValueError("Unexpected branch timetable")
        test = proof["test"]
        subset = tuple(proof["group"])
        if expected.pop(test, None) != subset:
            raise ValueError("Unexpected branch subset")
        loads = [0] * (len(subset) + 1)
        for weight, jobs in proof["routes"]:
            loads[len(set(jobs).intersection(subset))] += weight
        scale = proof["scale"]
        if test == "triple" and loads[2] + loads[3] > scale:
            raise ValueError("Triple inequality violated")
        if test == "same" and (loads[1] or loads[2] != scale):
            raise ValueError("Pair not together")
        if test == "different" and loads[2]:
            raise ValueError("Pair not separated")
    if expected:
        raise ValueError("Incomplete branches")
    return key


if __name__ == "__main__":
    keys = certified()
    print(f"Verified {len(keys)} distinct 21-bus exclusions")
    for family, shifts in sorted(keys):
        print(family, *shifts)
    plans = mixtures()
    if plans & keys:
        raise ValueError("Logical inconsistency")
    print(f"Verified {len(plans)} fractional covers")
    for proof in json.loads((HERE / "mixtures.json").read_text()):
        print(
            proof["family"],
            *proof["shifts"],
            "routes",
            len(proof["routes"]),
            "weight",
            str(sum(w for w, p in proof["routes"])) + "/" + str(proof["scale"]),
        )
        if proof["family"] == "code" and proof["shifts"] == [
            0,
            0,
            0,
            0,
            0,
            0,
            -10,
            -10,
        ]:
            print("Translation by 5 minutes also passes", checkmix(proof, 5))
    for key in sorted(verify_ties()):
        print("Exact fractional optimum 21", key)
    print(
        "Triple cut and both pair branches admit fractional covers", verify_branches()
    )
