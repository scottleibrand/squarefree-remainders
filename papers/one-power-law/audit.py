"""Audit the #print axioms lines and optionally replay an export in six checkers.

After replay.sh or lake build, run 'python3 export_audit.py' or
'python3 export_audit.py --all NEW_DIRECTORY' in a trusted checkout.
This tool executes Lean files. For untrusted inputs use a disposable sandbox.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
audit = here / "Audit.lean"
roots = re.findall(r'^import (\S+)$', audit.read_text(), re.M)
targets = re.findall(r'^#print axioms (\S+)$', audit.read_text(), re.M)

def check_reports(data):
    expected = set(targets)
    found = set()
    if not expected or len(expected) != len(targets):
        raise ValueError("missing or duplicate declarations in Audit.lean")
    for line in data.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)", line)
        if not match:
            raise ValueError("unexpected Lean output " + line)
        name, axioms = match.groups()
        if name in found:
            raise ValueError("duplicate report on " + name)
        found.add(name)
        extra = set(axioms.split(", ") if axioms else ()) - {"propext", "Classical.choice", "Quot.sound"}
        if extra:
            raise ValueError("unexpected axioms for " + name + " " + str(extra))
    if expected != found:
        raise ValueError("declaration mismatch " + str(expected ^ found))
    print("Validated", len(found), "reports", flush=True)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--all", type=Path, metavar="NEW_DIRECTORY")
    ap.add_argument("--reports", type=Path, help="check only these archived Lean axiom reports")
    args = ap.parse_args()
    if args.reports:
        if args.all:
            ap.error("--reports cannot be combined with --all")
        check_reports(args.reports.read_text())
        return
    dst = args.all.resolve() if args.all else None
    os.chdir(here)
    if not os.environ.get("LEAN_PATH"):
        os.environ["LEAN_PATH"] = subprocess.check_output(
            ["lake", "env", "printenv", "LEAN_PATH"], text=True).strip()
    os.environ["LEAN_PATH"] = str(here) + os.pathsep + os.environ["LEAN_PATH"]
    data = subprocess.check_output(
        ["lean", "-j1", "-DwarningAsError=true", "Audit.lean"], text=True)
    check_reports(data)
    if dst is None:
        return
    dst.mkdir(parents=True, exist_ok=False)
    (dst/"axioms.log").write_text(data)
    export = dst/"pair.ndjson"
    with export.open("wb") as out:
        subprocess.run(["leanexport", *roots, "--", *targets], stdout=out, check=True)
    digest = hashlib.sha256()
    with export.open("rb") as src:
        while chunk := src.read(1024*1024):
            digest.update(chunk)
    print(export.stat().st_size, "bytes, sha256", digest.hexdigest(), flush=True)
    subprocess.run([sys.executable, here/"kernels.py"],
                   cwd=dst, check=True)

if __name__ == "__main__":
    main()
