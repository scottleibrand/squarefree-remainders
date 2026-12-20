"""Find integer upper certificates with weighted residue-class tests.

Only the discovery tool uses linear programming. Each accepted leaf is
checked with integers and the saved proof has no numerical dependencies.
"""
import json
from math import isqrt
from pathlib import Path
from sys import argv
from time import monotonic


def primes(y):
    return [n for n in range(3, y+1, 2)
            if all(n % d for d in range(3, isqrt(n)+1, 2))]


def load(s):
    x = json.loads(Path(s).read_text())
    return x['y'], x['z'], x['next'], x['phases'], x['tree']


def cap(weights, q):
    bins = [0]*q
    for p, w in weights:
        bins[p % q] += w
    return max(bins)


def short(weights, qs):
    return sum(cap(weights, q) for q in qs) < sum(w for _, w in weights)


def dual(targets, qs):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    m, n = len(qs), len(targets)
    # Minimize total weight subject to a deficit of at least 1. The last
    # m variables are upper bounds for individual residue-class weights.
    row, col, val = [], [], []
    used = 0
    for i, q in enumerate(qs):
        labels = {}
        for j, p in enumerate(targets):
            r = p % q
            if r not in labels:
                labels[r] = used
                row.append(used)
                col.append(n+i)
                val.append(-1)
                used += 1
            row.append(labels[r])
            col.append(j)
            val.append(1)
    row.extend([used]*(n+m))
    col.extend(range(n+m))
    val.extend([-1]*n + [1]*m)
    a = coo_matrix((val, (row, col)), shape=(used+1, n+m)).tocsr()
    result = linprog([1]*n+[0]*m, A_ub=a, b_ub=[0]*used+[-1], method="highs")
    if not result.success:
        return None
    v = result.x[:n]
    for scale in [1, 2, 3, 4, 6, 10, 12, 24, 60, 100, 1000, 100000]:
        raw = np.rint(v*scale).astype(int)
        w = [(p, int(c)) for p, c in zip(targets, raw) if c > 0]
        if short(w, qs):
            return w
    return None


def certificate(ps, qs, counts, depth=0):
    counts[0] += 1
    if not ps:
        raise ValueError("positive relaxed branch")
    w = dual(ps, qs)
    if w:
        counts[1] += 1
        counts[2] += len(w)
        counts[3] = max(counts[3], depth)
        return {"w": w}
    q = qs[0]
    return {"q": q, "r": [certificate([p for p in ps if p % q != r],
                                       qs[1:], counts, depth+1) for r in range(q)]}


def verify(y, z, t, a, tree):
    qs = primes(y)
    ps = primes(t)
    if ps[-2:] != [z, t] or len(qs) != len(a):
        raise ValueError("endpoint")
    if not all(0 < r < q for r, q in zip(a, qs)):
        raise ValueError("phase")
    if not all(any(p != q and p % q == r for q, r in zip(qs, a)) for p in ps[:-1]):
        raise ValueError("strict witness")
    leaves = 0
    def check(node, targets, free):
        nonlocal leaves
        if "w" in node:
            w = node["w"]
            if any(p not in targets or type(c) is not int or c < 1 for p, c in w):
                raise ValueError("invalid weights")
            if not short(w, free):
                raise ValueError("failed leaf")
            leaves += 1
            return
        q, children = node["q"], node["r"]
        if q not in free or len(children) != q:
            raise ValueError("missing branch")
        for residue, child in enumerate(children):
            check(child, [p for p in targets if p % q != residue], [v for v in free if v != q])
    check(tree, ps, qs)
    print(f"y={y} strict through {z} ({len(ps)-1} primes). Relaxed fails at {t}, {leaves} leaves.")


def generate(y, z, t, a):
    start = monotonic()
    counts = [0, 0, 0, 0]
    tree = certificate(primes(t), primes(y), counts)
    verify(y, z, t, a, tree)
    print(y, counts, round(monotonic()-start, 3), flush=True)
    Path("build/proof%d.json" % y).write_text(json.dumps(
        dict(y=y, z=z, next=t, phases=a, tree=tree), separators=(',', ':'))+'\n')


if __name__ == '__main__':
    for s in argv[1:]:
        if s.endswith('.json'):
            verify(*load(s))
        else:
            y, z, t, *a = map(int, Path(s).read_text().split())
            generate(y, z, t, a)
