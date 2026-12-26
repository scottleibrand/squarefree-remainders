"""Gather the exact Lean inputs in an empty build directory."""
import hashlib
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
if not out.is_dir() or any(out.iterdir()):
    raise SystemExit("Supply an existing empty directory")
manifest = (root / "SHA256SUMS").read_bytes()
for line in manifest.decode().splitlines():
    digest, name = line.split()
    path = root / name
    if name.startswith("lean/") and not name.startswith("lean/Towell"):
        path = root.parent / "exception-tests" / name
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch for {path}")
    dest = out / name
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(data)
(out / "SHA256SUMS").write_bytes(manifest)
