# Zarr v3 shard alignment in xarray

[Candidate fix and regression tests](resolve.patch) · [Reproducer](minimal.py) · [Environment](versions.txt) · [xarray license](XARRAY-LICENSE)

A 32-element shard contains four chunks of eight elements. If four Dask tasks write those chunks separately, each can replace the same physical object. On xarray 2026.12.0 and [main at b4210c3](https://github.com/pydata/xarray/blob/b4210c3c05f832360afe696a587a1d72453e70de/xarray/backends/zarr.py#L1368-L1421), specifying the shard as a tuple triggers the overlap check. An equivalent list or mapping can bypass it. See [#10831](https://github.com/pydata/xarray/issues/10831) and [#11117](https://github.com/pydata/xarray/pull/11117).

Run `python minimal.py` with xarray 2026.12.0, dask[array] 2026.11.0 and zarr 3.5.0. It creates temporary stores and checks the proposed writes with `compute=False`. The unpatched output is

```text
(32,) blocked
[32] accepted
{'shape': (32,)} accepted
```

All three should be blocked with the default safety check. With `align_chunks=True`, the tasks should instead align with physical shard boundaries. The patch uses the resolved storage dimensions when necessary. Apply it from the pinned xarray checkout with `git apply /path/to/resolve.patch` and run `python -m pytest xarray/tests/backends/test_zarr.py` in the project's test environment.

In separate eight-thread trials on macOS, list specifications with default settings and mapping specifications with alignment requested both lost data on writes of [the tutorial air-temperature array](https://github.com/pydata/xarray-data/blob/a35297e9da2cc99c811014f0c8a4297345a5c28d/air_temperature.nc). Each of six affected writes per version reopened with missing values. The synchronous and aligned tuple controls round-tripped exactly. On patched main the three unsafe list writes were rejected and all three realigned writes round-tripped exactly. Counts depend on scheduling.

OpenAI Codex generated the examples, candidate patch and tests. The patch includes xarray source context under the included license. This is independent test material.
