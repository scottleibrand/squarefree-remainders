"""Optional discovery with OR-Tools 9.14.6206, writing to a fresh directory."""

import sys
from pathlib import Path

from ortools.sat.python import cp_model

from verify import BASE, read_duties


def solve(path, outdir):
    data = read_duties(path)
    m = cp_model.CpModel()
    sessions = []
    keys = []
    for i, work in data.items():
        energy = 1260
        for j, (s, t) in enumerate(work):
            before = m.new_int_var(0, 1260, f"c{i}_{j}")
            m.add(before == energy - 3 * (t - s))
            nxt = work[j + 1][0] if j + 1 < len(work) else work[0][0] + 1440
            a, b = t * 7, nxt * 7
            q = m.new_int_var(0, min(1260, b - a), f"q{i}_{j}")
            begin = m.new_int_var(a, b, f"s{i}_{j}")
            end = m.new_int_var(a, b, f"e{i}_{j}")
            if a == b:
                energy = before
                continue
            sessions.append(m.new_interval_var(begin, q, end, f"work{i}_{j}"))
            sessions.append(
                m.new_interval_var(begin + 7 * 1440, q, end + 7 * 1440, f"next{i}_{j}")
            )
            keys.append((i, j, begin, q))
            energy = m.new_int_var(0, 1260, f"energy{i}_{j}")
            m.add(energy == before + q)
        m.add(energy == 1260)
    m.add_cumulative(sessions, [1] * len(sessions), 8)
    h = cp_model.CpSolver()
    h.parameters.num_search_workers = 1
    h.parameters.max_time_in_seconds = 45
    h.parameters.random_seed = 1
    status = h.solve(m)
    print(
        path.name,
        h.status_name(status),
        round(h.wall_time, 2),
        h.num_branches,
        h.num_conflicts,
        flush=True,
    )
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        out = outdir / path.name
        with out.open("w") as f:
            print("bus,after_trip,start_tick,duration_ticks", file=f)
            for i, j, start, t in keys:
                if h.value(t):
                    print(i, j + 1, h.value(start), h.value(t), sep=",", file=f)
    else:
        raise RuntimeError("No solution found in time. This is inconclusive.")


if __name__ == "__main__":
    directory = Path(sys.argv[1])
    directory.mkdir()
    for path in sorted((BASE / "plans").glob("*.csv")):
        solve(path, directory)
