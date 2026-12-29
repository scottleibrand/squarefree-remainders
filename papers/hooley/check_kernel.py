#!/usr/bin/env python3
"""Independently recheck the proof terms of all declarations in audit.txt with Nanoda."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOTS = ("HooleyDistribution", "CenterDecimal", "DeltaOrderProof")
AXIOMS = ("propext", "Classical.choice", "Quot.sound")


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="fresh output of replay.py --build-dir")
    parser.add_argument("--print-statements", action="store_true", help="include the checker's statement rendering")
    args = parser.parse_args()
    obj = args.build.resolve()
    targets = (HERE / "audit.txt").read_text().splitlines()
    if not targets or "" in targets or len(set(targets)) != len(targets):
        raise RuntimeError("Missing or repeated audit targets")
    for row in (HERE / "lean.sha256").read_text().splitlines():
        expected, name = row.split("  ")
        module = obj / Path(name).name
        if digest(HERE / name) != expected or digest(module) != expected:
            raise ValueError("Source mismatch for " + name)
        if not module.with_suffix(".olean").is_file():
            raise ValueError("Missing compiled module for " + name)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj), os.environ.get("LEAN_PATH", "")]))
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp).resolve()
        export = directory / "proof.ndjson"
        config = directory / "proof.json"
        with export.open("wb") as handle:
            subprocess.run(["leanexport", *ROOTS, "--", *targets], stdout=handle, check=True, env=env)
        print("Exported " + str(len(targets)) + " audited declarations with dependencies.")
        print("Local export SHA-256 " + digest(export), flush=True)
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": AXIOMS,
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True,
            "string_extension": True,
            "pp_declars": targets,
            "pp_to_stdout": True,
            "pp_options": {"proofs": False},
            "print_success_message": True,
        }))
        result = subprocess.run(["nanoda_bin", str(config)], capture_output=True, text=True)
        report = result.stdout + result.stderr
        if args.print_statements or result.returncode:
            print(report, end="")
        result.check_returncode()
        if not re.search(r"(?m)^Checked [0-9]+ declarations with no errors$", report):
            raise RuntimeError("No confirmation from Nanoda")
        for target in targets:
            if not re.search(r"(?m)^theorem " + re.escape(target) + r"(?=[.\s])", report):
                raise RuntimeError("No checked theorem printed for " + target)
            print("Checked " + target)
        print("Allowed axioms: " + ", ".join(AXIOMS))
        print(re.search(r"(?m)^Checked [0-9]+ declarations with no errors$", report).group(0))


if __name__ == "__main__":
    main()
