# Three regression checks for SciPy and pandas

OpenAI Codex generated these examples, candidate patches, regression tests and technical notes. This is independent test material. No upstream acceptance or endorsement is implied. Each patch includes context from the corresponding project under its included license.

Run `python check.py` in an environment with NumPy 2.5.5, pandas 3.1.2 and SciPy 1.18.1. The script checks the workarounds and prints the library results. Add `--strict` to require all three library results to be correct. The workarounds are limited to the exact examples below.

## SciPy sampling at large offsets

```python
import numpy as np
from scipy.stats import qmc
from scipy.spatial.distance import pdist

o = np.array([500_000, 4_500_000])
p = qmc.PoissonDisk(d=2, radius=.25, rng=0, l_bounds=o, u_bounds=o + 2.5)
points = p.fill_space()
print(len(points), pdist(points).min())
```

The minimum observed distance is 0.01417 m against a requested 0.25 m. At the second coordinate the grid's float32 spacing is 0.5 m. [precision.patch](precision.patch) stores the coordinates in float64, doubling the grid's coordinate storage. Recompute around zero and translate, checking the final distances, if a new sample is acceptable. This changes the generated sample.

Base [SciPy 76d9fe3](https://github.com/scipy/scipy/tree/76d9fe3e8ef2422828c66125768545f236876bd9). The new test failed before the change. Afterward 24 TestPoisson tests passed and 11 were skipped using the checkout's QMC code with released binary dependencies. [Version output](scipy-version.txt) (temporary build paths omitted) · [SciPy license](SCIPY-LICENSE.txt)

## pandas union of interleaved observations

```python
import pandas as pd
t = pd.date_range("2025-01-01", periods=6, freq="ns", unit="ns")
print(t[::2].union(t[1::2]))
```

All six timestamps should survive in order with a 1 ns frequency. The example returns an empty index. [union.patch](union.patch) keeps the half-step and exclusive stop in integer arithmetic. For this timezone-naive example use a sorted union of the underlying datetime arrays and reconstruct the index. Time zones, missing values and metadata require separate care.

## pandas restoring a column

```python
import pandas as pd
df = pd.DataFrame([[10, 20, 30]]).drop(columns=1)
df[1] = 20
print(df.to_dict("records"))
```

Column 2 changes from 30 to 20 and column 1 gets 30. [insert.patch](insert.patch) restricts the midpoint shortcut to a true interior insertion and computes the exclusive stop for exactly three labels. In this example converting the compact labels to an explicit index before assignment avoids the shortcut.

Both pandas diffs target [4df45fc](https://github.com/pandas-dev/pandas/tree/4df45fc08a4dc25364f0c97fdf080666e8060836). Apply each independently to a clean tree with `git apply`. Local replay with temporary copies of pandas 3.1.2 reproduced 12 failing regression cases, then eight passed with insertion fixed and all 12 passed with both fixes. [Replay log](pandas.log) · [Version output](pandas-version.txt) · [pandas license](PANDAS-LICENSE)

## Related checks

[Zarr v3 shard alignment in xarray](xarray/) · [Candidate patch and tests](xarray/resolve.patch)
