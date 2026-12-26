"""A deterministic pre-write check. All target stores are temporary and empty."""
from tempfile import TemporaryDirectory
import numpy as np
import xarray as xr

if __name__ == "__main__":
    a = xr.DataArray(np.arange(1, 257, dtype="int32"), dims="x", name="obs").chunk(x=8)
    for spec in ((32,), [32], {"shape": (32,)}):
        with TemporaryDirectory() as directory:
            try:
                a.to_zarr(directory, mode="w", zarr_format=3, consolidated=False,
                          encoding={"obs": {"chunks": (8,), "shards": spec}},
                          compute=False)
            except ValueError as err:
                if "would overlap" not in str(err):
                    raise
                print(repr(spec), "blocked")
            else:
                print(repr(spec), "accepted")
