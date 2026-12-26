"""Re-run a price or fractional cover search. No output files are replaced."""

import argparse
import ctypes as c
import json
import math
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from highspy import Highs, kHighsInf

from check import HERE, best_route, checkmix, checkproof, trips


def library(tmp):
    shared = Path(tmp) / "separate.so"
    subprocess.run(
        [
            "c++",
            "-std=c++17",
            "-O3",
            "-shared",
            "-fPIC",
            str(HERE / "separate.cpp"),
            "-o",
            str(shared),
        ],
        check=True,
    )
    lib = c.CDLL(str(shared))
    V = np.ctypeslib.ndpointer(np.int32, flags="C_CONTIGUOUS")
    F = np.ctypeslib.ndpointer(np.float64, flags="C_CONTIGUOUS")
    lib.optimize.argtypes = [c.c_int, V, V, F, V, F, c.c_int]
    lib.optimize.restype = c.c_double
    return lib


def recover(support, x):
    """Choose a rational point on tight equations when ceiling has no room."""
    from scipy.linalg import qr
    from sympy import ZZ
    from sympy.polys.matrices import DomainMatrix

    mask = abs(x @ support - 1) < 1e-7
    A = np.column_stack((np.ones(len(support), dtype="i"), support[:, mask]))
    b = [21] + [1] * np.count_nonzero(mask)
    ids = qr(A.astype("d"), pivoting=True, mode="economic")[2][: len(support)]
    matrix = DomainMatrix.from_list(A[:, ids].T.tolist(), ZZ)
    rhs = DomainMatrix.from_list([[b[j]] for j in ids], ZZ)
    y, z = matrix.solve_den(rhs, method="rref")
    nums = [int(v[0]) for v in y.to_list()]
    scale = int(z)
    factor = math.gcd(scale, *nums) * (1 if scale > 0 else -1)
    return [v // factor for v in nums], scale // factor


def mixture(recipe, rows, weights):
    x = np.asarray(weights)
    support = np.array(rows)[x > 1e-12]
    x = x[x > 1e-12]
    for scale in (10**5, 10**6, 10**7, 10**8, None):
        if scale:
            nums = [math.ceil(scale * t) for t in x]
        else:
            nums, scale = recover(support, x)
        if min(nums) < 0 or sum(nums) > 21 * scale:
            continue
        routes = [
            [w, np.flatnonzero(row).tolist()]
            for w, row in zip(nums, support, strict=True)
            if w
        ]
        result = dict(recipe, scale=scale, routes=routes)
        try:
            checkmix(result)
            return result
        except ValueError:
            continue
    raise ValueError("Could not reconstruct an exact mixture from this LP basis")


def separate(lib, s, d, q, variant):
    n = len(s)
    rows = np.zeros((n, n), dtype=np.int32)
    scores = np.zeros(n)
    top = lib.optimize(n, s, d, q, rows, scores, variant)
    return top, scores, rows


def groups(s, d, p, mode):
    if mode == "full":
        return list(range(len(d)))
    if mode == "lines":
        return [i if p[i] < d[i] else 1000 + d[i] for i in range(len(d))]
    if mode == "middle":
        return [i if t < 620 or t > 1020 else 1000 + d[i] for i, t in enumerate(s)]
    raise ValueError(mode)


def solve(lib, recipe, limit):
    jobs = trips(recipe["family"], recipe["shifts"])
    s = np.array([t for t, d, l in jobs], dtype="i")
    d = np.array([d for t, d, l in jobs], dtype="i")
    a, b, phase = recipe["window"]
    width = b - a
    release = (7 * s + phase) // 10
    deadline = (7 * (s + d + 180) + phase) // 10
    p = np.maximum(
        0, np.minimum(d, np.minimum(release + d - a, b - deadline + d))
    ).astype(float)
    deficit = 21 * width - p.sum()
    labels = groups(s, d, p, recipe["mode"])
    keys = sorted(set(labels))
    encoding = np.array([[int(x == key) for key in keys] for x in labels], dtype=float)
    radius = recipe["box"]
    lo = np.array(
        [-min(radius, min(p[i] for i, l in enumerate(labels) if l == k)) for k in keys]
    )
    m = len(keys)
    lp = Highs()
    for name, value in [
        ("threads", 1),
        ("output_flag", False),
        ("presolve", "off"),
        ("solver", "simplex"),
    ]:
        lp.setOptionValue(name, value)
    lp.addCols(m, encoding.sum(axis=0), lo, np.full(m, radius), 0, [], [], [])
    lp.setMaximize()
    known = set()
    support = []
    q = p
    wide = False
    for step in range(limit):
        top, scores, paths = separate(lib, s, d, q, step % 4)
        if q.sum() - 21 * top > 1e-5:
            for scale in (
                1,
                2,
                3,
                6,
                12,
                60,
                120,
                1000,
                10000,
                100000,
                1000000,
                10000000,
            ):
                prices = np.rint(q * scale).astype(int).tolist()
                if min(prices) < 0:
                    continue
                cap = best_route(jobs, prices)
                if sum(prices) > 21 * cap:
                    proof = dict(recipe, prices=prices, sum=sum(prices), maximum=cap)
                    checkproof(proof)
                    return proof
        paths = paths[scores > width + (1e-8 if step else -1e-7)]
        rhs = np.rint(width - paths @ p)
        X = np.rint(paths @ encoding)
        keep = []
        for i, x in enumerate(X):
            key = x.tobytes(), rhs[i]
            if key not in known:
                known.add(key)
                keep.append(i)
        if not keep:
            break
        X = X[keep]
        support.extend(paths[keep])
        I, J = np.nonzero(X)
        offset = np.r_[0, np.cumsum(np.bincount(I, minlength=len(X)))]
        lp.addRows(
            len(X), np.full(len(X), -kHighsInf), rhs[keep], len(I), offset, J, X[I, J]
        )
        lp.run()
        if lp.getObjectiveValue() <= deficit + 1e-7:
            if recipe["mode"] != "full":
                break
            if not wide:
                wide = True
                lp.changeColsBounds(m, np.arange(m), -p, width - p)
                lp.run()
            if lp.getObjectiveValue() <= deficit + 1e-7:
                return mixture(recipe, support, lp.getSolution().row_dual)
        q = p + encoding @ lp.getSolution().col_value
    raise ValueError("No certificate found. This outcome is inconclusive.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bank", choices=["prices", "mixtures"], default="prices")
    cli.add_argument("--index", type=int, default=14, help="zero-based recipe index")
    cli.add_argument("--steps", type=int, default=100)
    args = cli.parse_args()
    entry = json.loads((HERE / (args.bank + ".json")).read_text())[args.index]
    recipe = {key: entry[key] for key in ("family", "shifts", "window", "mode", "box")}
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(solve(library(tmp), recipe, args.steps)))
