"""Rebuild schedules from cached search weights, or fit weights from scratch."""

import argparse
import ctypes as c
import json
import subprocess
import tempfile
from bisect import bisect_left
from pathlib import Path

import numpy as np

from check import checkproof, trips
from plans import RECIPES, ROOT, check_plan


def library(tmp):
    out = Path(tmp) / "paths.so"
    subprocess.run(
        [
            "c++",
            "-O3",
            "-std=c++17",
            "-fPIC",
            "-shared",
            str(ROOT / "paths.cpp"),
            "-o",
            str(out),
        ],
        check=True,
    )
    lib = c.CDLL(str(out))
    V = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
    F = np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS")
    lib.partition.argtypes = [c.c_int, V, F, F, F]
    lib.partition.restype = c.c_double
    lib.search.argtypes = [
        c.c_int,
        c.c_int,
        V,
        F,
        F,
        c.c_double,
        c.c_int,
        c.c_int,
        c.c_double,
        V,
    ]
    lib.search.restype = c.c_int
    return lib


def diagram(data, prices, reverse):
    """Zero-suppressed decision diagram of maximum-price feasible routes.

    Identically zero prices retain every feasible route, including the empty
    route. The backward battery-value pass avoids exploring dominated edges.
    """
    jobs = sorted(
        ((2000 - s - d if reverse else s, d, j) for j, (s, d, _) in enumerate(data)),
        key=lambda x: (x[0], -x[1]),
    )
    n = len(jobs)
    if n > 384:
        raise ValueError("The C++ masks support at most 384 trips")
    starts = [s for s, d, i in jobs] + [2400]
    jump = [bisect_left(starts, s + d) for s, d, i in jobs]
    best = np.zeros((n + 1, 1261), dtype=np.int64)
    energy = np.arange(1261)
    can_skip = np.zeros_like(best, dtype=bool)
    can_take = np.zeros_like(best, dtype=bool)
    for j in reversed(range(n)):
        s, d, i = jobs[j]
        k = jump[j]
        no = best[j + 1, np.minimum(1260, energy + 7 * (starts[j + 1] - s))]
        yes = (
            prices[i]
            + best[k, np.clip(energy - 3 * d + 7 * (starts[k] - s - d), 0, 1260)]
        )
        yes[: 3 * d] = -1
        best[j] = np.maximum(no, yes)
        can_skip[j] = no >= yes
        can_take[j] = no <= yes
    if 21 * best[0, 1260] != sum(prices):
        raise ValueError("A maximum-price restriction would be unsound here")

    # Node zero is the accepting terminal. A negative skip target means that
    # this trip cannot be skipped on a maximum-price route.
    nodes = [(n, -1, -1)]
    unique = {}
    states = {}

    def visit(j, e):
        if j == n:
            return 0
        key = j, e
        if key in states:
            return states[key]
        s, d, _ = jobs[j]
        skip = (
            visit(j + 1, min(1260, e + 7 * (starts[j + 1] - s)))
            if can_skip[j, e]
            else -1
        )
        if not can_take[j, e]:
            states[key] = skip
            return skip
        k = jump[j]
        take = visit(k, min(1260, e - 3 * d + 7 * (starts[k] - s - d)))
        node = j, skip, take
        if node not in unique:
            unique[node] = len(nodes)
            nodes.append(node)
        states[key] = unique[node]
        return states[key]

    root = visit(0, 1260)
    if root != len(nodes) - 1:
        raise ValueError("Missing root")
    return np.array(nodes, dtype="i"), np.array([i for _, _, i in jobs])


def fit(lib, nodes, order, tight):
    from scipy.optimize import minimize

    n = len(order)

    def objective(w):
        grad = -np.ones(n)
        logz = np.zeros(len(nodes))
        value = lib.partition(len(nodes), nodes, w, grad, logz)
        return value - w.sum(), grad

    result = minimize(
        objective,
        np.zeros(n),
        method="L-BFGS-B",
        jac=True,
        options={"maxiter": 1000 if tight else 600, "maxcor": 20, "ftol": 1e-11},
    )
    print(f"  fit iterations {result.nit}, max residual {max(abs(result.jac)):.3g}")
    weights = np.zeros(n)
    weights[order] = result.x
    return weights


def write_plan(path, jobs, assignment):
    with path.open("w") as out:
        print("bus,line,departure_min,arrival_min,battery_end_min", file=out)
        for bus in range(21):
            end = 0
            energy = 1260
            for i in np.flatnonzero(assignment == bus):
                s, d, name = jobs[i]
                energy = min(1260, energy + 7 * (s - end)) - 3 * d
                end = s + d
                print(
                    bus + 1, name, s, end, format(energy / 3, ".14g"), sep=",", file=out
                )


def rebuild(lib, name, out, refit=False):
    shifts, reverse, alpha = RECIPES[name]
    family = name.split("-")[0]
    data = trips(family, shifts)
    n = len(data)
    prices = [0] * n
    for proof in json.loads((ROOT / "tight.json").read_text()):
        if (family, shifts) == (proof["family"], tuple(proof["shifts"])):
            checkproof(proof, tight=True)
            prices = proof["prices"]
    nodes, order = diagram(data, prices, reverse)
    if refit:
        args = diagram(data, prices, False) if reverse else (nodes, order)
        weights = fit(lib, *args, any(prices))
    else:
        key = "code-7h-paper2" if name == "code-7h-radius5" else name
        weights = np.array(
            json.loads((ROOT / "weights.json").read_text())[key], dtype=float
        )
    if weights.shape != (n,) or not np.isfinite(weights).all():
        raise ValueError("Invalid search weights")
    z = np.empty(len(nodes))
    lib.partition(len(nodes), nodes, alpha * weights[order], np.zeros(n), z)
    plan = np.empty(n, dtype="i")
    penalty = PENALTIES.get(name, 0.0)
    served = lib.search(
        n, len(nodes), nodes, z, alpha * weights[order], penalty, 1500, 1, 0.01, plan
    )
    if served != n:
        raise ValueError(f"{name} beam exhausted at {served}/{n}")
    assignment = np.empty(n, dtype="i")
    assignment[order] = plan
    path = out / (name + ".csv")
    write_plan(path, data, assignment)
    same = path.read_bytes() == (ROOT / "plans" / path.name).read_bytes()
    print(check_plan(name, path), f"nodes {len(nodes)}, matches archived CSV {same}")


PENALTIES = {
    "code-7h-strict4-frontier": 0.5,
    "table-7h-paper5-fewest": 0.5,
    "code-7h-paper2-fewest": 0.5,
    "code-7h-paper2-line-minutes": 0.5,
}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--fit", action="store_true", help="re-estimate weights numerically"
    )
    parser.add_argument("--case", choices=list(RECIPES))
    parser.add_argument(
        "--out", type=Path, help="optional new directory for regenerated CSVs"
    )
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        if args.out is not None:
            args.out.mkdir()
        lib = library(tmp)
        for name in [args.case] if args.case else RECIPES:
            rebuild(lib, name, args.out or Path(tmp), args.fit)
