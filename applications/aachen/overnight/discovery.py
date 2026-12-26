"""Optional three-hour search. Only the small integer price/plan checks matter for the proof."""

import numpy as np
from scipy.optimize import LinearConstraint, linprog, milp

from check import PRICE, jobs


def patterns(cap, durations):
    if not durations:
        if cap < 24:  # maximal since 24 is the least duration
            yield ()
        return
    d = durations[0]
    for count in range(cap // d + 1):
        for tail in patterns(cap - count * d, durations[1:]):
            yield (count,) + tail


if __name__ == "__main__":
    times = sorted(PRICE, reverse=True)
    profiles = np.array(list(patterns(180, times)))
    assert profiles.shape == (96, 8)
    assert max(profiles @ [PRICE[t] for t in times]) == 72
    print("trip durations", *times, "maximal profiles", len(profiles))
    for name in ["code", "table"]:
        durations = [b - a for l, a, b in jobs(name)]
        demand = np.array([durations.count(d) for d in times])
        # Any excess slots can be deleted, so use cover constraints.
        fit = milp(
            np.ones(len(profiles)),
            integrality=1,
            constraints=LinearConstraint(profiles.T, demand, np.inf),
            options={"mip_rel_gap": 0},
        )
        dual = linprog(-demand, A_ub=profiles, b_ub=np.ones(len(profiles)))
        assert fit.success and dual.success
        print(name, "LP", -dual.fun, "bins", round(fit.fun))
        for k, row in zip(fit.x, profiles, strict=True):
            if k > 0.5:
                print(round(k), "".join(map(str, row)))
