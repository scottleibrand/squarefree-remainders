# FLORIS wind rose sector boundaries

[Candidate fix and regression tests](sectors.patch) for [FLORIS develop at 80aabb5](https://github.com/NatLabRockies/floris/tree/80aabb5106ac601a82ae8e9908a604eac146abf5). OpenAI Codex generated the patch, tests and notes. The source excerpts are covered by the [FLORIS BSD license](FLORIS-LICENSE.txt).

With edges at 0°, 30°, …, 360°, both conversions drop directions from 345° up to 360° before normalizing. The patch wraps directions relative to the first explicit edge and retains the north-centered default.

```python
import numpy as np
from floris import TimeSeries

ts = TimeSeries(np.arange(360.0), 8.0, 0.06)
for convert in (ts.to_WindRose, ts.to_WindTIRose):
    freq = convert(wd_edges=np.linspace(0, 360, 13)).freq_table.ravel()
    print(freq[0], freq[-1], freq.sum())
```

The first and last frequencies should both equal 1/12. Before the change they were 30/345 and 15/345. The total is one in either case.

In a development checkout with FLORIS installed in editable mode, apply the downloaded patch and run the tests.

```sh
git apply /path/to/sectors.patch
python -m pytest -q tests/wind_data_integration_test.py
```

Six new parameter cases failed on unpatched code. All 43 tests in the file passed after applying the change.
