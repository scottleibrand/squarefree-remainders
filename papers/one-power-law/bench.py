"""Repeated timings with exact output comparison. Python 3, a C++17 compiler, no pip.

The two C++ computation times start before building the local data and
end when the entire histogram has been accumulated, before sorting and
text output. End-to-end time includes starting the process, sorting,
writing and reading the full output. Python times are in-process and
include building the local data. Compare like with like.
"""
import argparse
import csv
from hashlib import sha256
import os
from pathlib import Path
from statistics import median
import subprocess
from time import perf_counter
from exact import check_histogram, graph_histogram, square_data, translation_histogram

HERE = Path(__file__).resolve().parent


def build():
    (HERE / "build").mkdir(exist_ok=True)
    for task in ("orbit", "graph"):
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3", "-Wall",
                        "-Wextra", "-Werror", task + ".cpp", "-o", "build/" + task],
                       check=True, cwd=HERE)


def benchmark(cutoff, runs, python):
    if python:
        impl = {"orbit": translation_histogram, "graph": graph_histogram}
    reference = None
    rows = []
    for i in range(1, runs+1):
        for algo in (("orbit", "graph") if i % 2 else ("graph", "orbit")):
            start = perf_counter()
            if python:
                T, h, count = impl[algo](square_data(cutoff))
                kernel = perf_counter() - start
                wall = ""
                check_histogram(square_data(cutoff), (T, h, count))
                header = f"{T} {sum(h.values())}\n"
                output = (header + "".join(f"{k} {h[k]}\n" for k in sorted(h))).encode()
                bins = len(h)
            else:
                p = subprocess.run(["build/" + algo, str(cutoff)], cwd=HERE,
                                   check=True, capture_output=True)
                wall = perf_counter() - start
                output = p.stdout
                D, count, bins, seconds = p.stderr.split()
                assert int(D) == cutoff and int(bins) + 1 == output.count(b"\n")
                kernel = float(seconds)
            if reference is None:
                reference = output
            if output != reference:
                raise ValueError(f"histogram mismatch at D={cutoff}")
            rows.append([("Python" if python else "C++"), cutoff, i, algo,
                         int(count), int(bins), kernel, wall, sha256(output).hexdigest()])
    return rows


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--runs", type=int, default=7)
    parser.add_argument("--cpu", type=int)
    parser.add_argument("--out", type=Path, default=HERE/"build"/"timings.csv")
    args = parser.parse_args()
    if args.cpu is not None:
        os.sched_setaffinity(0, {args.cpu})
    build()
    hashes = {}
    with args.out.open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(("language", "cutoff", "trial", "method", "states", "bins",
                      "kernel_seconds", "end_to_end_seconds", "output_sha256"))
        for python in (False, True):
            for D in ([7, 11, 13, 17, 19, 23] if python else [7, 11, 13, 17, 19, 23, 29, 31]):
                rows = benchmark(D, args.runs, python)
                if hashes.setdefault(D, rows[0][-1]) != rows[0][-1]:
                    raise ValueError(f"cross-language output mismatch at {D}")
                out.writerows(rows)
                f.flush()
                a, b = [median(r[6] for r in rows if r[3] == m) for m in ("orbit", "graph")]
                print(rows[0][0], D, round(a, 7), round(b, 7), round(a/b, 2), flush=True)


if __name__ == "__main__":
    main()
