"""Locate the shared library shipped with python-flint on macOS or Linux."""
from pathlib import Path
import flint

def library():
    root=Path(flint.__file__).resolve().parent
    libraries=list((root/'.dylibs').glob('libflint*.dylib'))+list((root.parent/'python_flint.libs').glob('libflint*.so*'))
    if len(libraries)!=1:
        raise RuntimeError("Use a python-flint 0.9.0 binary wheel with a bundled FLINT library")
    return libraries[0]
