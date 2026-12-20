"""Offline examples. Run with --strict to fail on any upstream regression."""
import sys
import numpy as np
import pandas as pd
import scipy
from scipy.spatial.distance import pdist
from scipy.stats import qmc

print("pandas", pd.__version__, "NumPy", np.__version__, "SciPy", scipy.__version__)

def sites(offset):
    sampler = qmc.PoissonDisk(d=2, radius=.25, rng=0,
                              l_bounds=offset, u_bounds=offset + 2.5)
    return sampler.fill_space()

origin = np.array([500_000, 4_500_000])
original = sites(origin)
translated = sites(np.zeros(2)) + origin
spacing = pdist(original).min()
print("Minimum spacing (m)", spacing, "after translation", pdist(translated).min())
assert pdist(translated).min() >= .25

times = pd.date_range("2025-01-01", periods=6, freq="ns", unit="ns")
a, b = times[::2], times[1::2]
merged = a.union(b)
# This example uses timezone-naive timestamps in the same unit, with no NaT.
safe = pd.DatetimeIndex(np.union1d(a.to_numpy(), b.to_numpy()), freq="infer")
print("Timestamp count", len(merged), "from sorted unique values", len(safe))
assert safe.equals(times) and safe.freq == times.freq

frame = pd.DataFrame([[10, 20, 30]]).drop(columns=1)
safe_frame = frame.copy()
safe_frame.columns = pd.Index(list(frame.columns))
safe_frame[1] = 20
frame[1] = 20
expected = [(0, 10), (2, 30), (1, 20)]
print("Restored labels and values", list(frame.iloc[0].items()))
print("Using explicit labels", list(safe_frame.iloc[0].items()))
assert list(safe_frame.iloc[0].items()) == expected
if "--strict" in sys.argv:
    assert spacing >= .25
    assert merged.equals(times) and merged.freq == times.freq
    assert list(frame.iloc[0].items()) == expected
