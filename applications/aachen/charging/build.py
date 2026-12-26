"""Reconstruct all charging witnesses with the recorded deterministic recipes."""

import argparse
import csv
import subprocess
import tempfile
from pathlib import Path

from check import CASES, HERE, LINES, SHIFTS, departures, require, verify

# Selected successful recipes. They are disclosed so the discovery does not
# have to be rerun. No comparison of discovery runtimes is intended.
# width, balance, noise, seed, reverse, priority %, gap, reserve, price, pressure
RECIPES = {
    "five-3h": (512, 0, 5000, 77164, True, 0, 0, 0, 10000, 0),
    "code-3h": (256, 3, 70000, 85848, False, 75, 1, 1, 0, 0),
    "table-3h": (256, 2, 5000, 35902, True, 90, 0, 0, 0, 0),
    "code-7h": (256, 2, 100000, 31414, True, 0, 0, 0, 0, 0),
    "table-7h": (256, 1, 20000, 7578, True, 25, 0, 0, 0, 0),
    "code-7h-shift": (512, 2, 10000, 803015, True, 0, 0, 0, 5000, 1000),
    "table-7h-paper": (256, 1, 10000, 935011, True, 0, 0, 0, 10000, 3000),
}


def first_fit(trips, B):
    last = []
    paths = []
    for s, d, name in trips:
        for k, (e, charge) in enumerate(last):
            if e <= s and min(B * 180, charge + (s - e) * B) >= d * 180:
                break
        else:
            k = len(last)
            paths.append([])
            last.append((0, B * 180))
        e, charge = last[k]
        charge = min(B * 180, charge + (s - e) * B) - d * 180
        last[k] = (s + d, charge)
        paths[k].append((s, d, name))
    return paths


def discover(executable, label, recipe=None):
    family, hours, *_ = label.split("-")
    lines = LINES[family]
    B = 60 * int(hours[:-1])
    k = CASES[label]
    raw = departures(lines, SHIFTS.get(label, [0] * len(lines)))
    trips = sorted(
        (s, e - s, name) for name, alltrips in raw.items() for s, e in alltrips
    )
    if B == 960:
        return first_fit(trips, B)
    width, p, noise, seed, reverse, priority, gap, reserve, weight, pressure = (
        recipe or RECIPES[label]
    )
    # A complete reversed chain is feasible exactly when its forward chain
    # is feasible. The common reflection point 2000 is arbitrary.
    jobs = [(2000 - s - d if reverse else s, d, j) for j, (s, d, _) in enumerate(trips)]
    jobs.sort(key=lambda item: (100 * item[0] - priority * item[1], -item[1]))
    a, b = (540, 1373) if B == 180 else (470, 1375)
    if reverse:
        a, b = 2180 - b, 2180 - a
    cmd = [str(executable)] + list(
        map(str, [k, width, B, seed, noise, p, gap, reserve, a, b, weight, pressure])
    )
    payload = "\n".join([str(len(jobs))] + [f"{s} {d}" for s, d, _ in jobs]) + "\n"
    out = subprocess.run(
        cmd, text=True, input=payload, check=True, stdout=subprocess.PIPE
    )
    ids = list(map(int, out.stdout.split()))
    groups = [[] for _ in range(k)]
    for (_, _, i), bus in zip(jobs, ids, strict=True):
        require(0 <= bus < k, "invalid bus")
        groups[bus].append(trips[i])
    return [sorted(ls) for ls in groups]


def emit(label, paths, path):
    B = 60 * int(label.split("-")[1][:-1])
    with path.open("w", newline="") as stream:
        w = csv.writer(stream, lineterminator="\n")
        w.writerow(["bus", "line", "departure_min", "arrival_min", "battery_end_min"])
        for i, ls in enumerate(paths, start=1):
            e = 0
            charge = B * 180
            for s, d, name in ls:
                require(s >= e, "overlap")
                charge = min(B * 180, charge + (s - e) * B) - d * 180
                require(charge >= 0, "depleted")
                e = s + d
                text = (
                    str(charge // 180) if charge % 180 == 0 else f"{charge / 180:.10f}"
                )
                w.writerow([i, name, s, e, text])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--exe", type=Path, help="prebuilt search.cpp executable")
    cli.add_argument(
        "--out", type=Path, help="write the reconstructed CSVs to a new folder"
    )
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp)
        out = args.out or root
        if args.out:
            out.mkdir()
        executable = args.exe.resolve() if args.exe else root / "beam"
        if args.exe is None:
            subprocess.run(
                [
                    "c++",
                    "-std=c++17",
                    "-O3",
                    str(HERE / "search.cpp"),
                    "-o",
                    str(executable),
                ],
                check=True,
            )
        for label in CASES:
            path = out / (label + ".csv")
            emit(label, discover(executable, label), path)
            print(verify(label, path), flush=True)
            require(
                path.read_bytes() == (HERE / "plans" / path.name).read_bytes(),
                "CSV differs from saved witness",
            )
        print("All regenerated charging CSVs match byte for byte.")


if __name__ == "__main__":
    main()
