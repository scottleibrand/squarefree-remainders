#!/usr/bin/env python3
"""Compile the reader-facing statement after replay.py and independently check that single target."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="compiled replay of the NoTies closure")
    build = parser.parse_args().build.resolve()
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        source = tmp / "Question.lean"
        shutil.copyfile(BASE / source.name, source)
        print("Question.lean SHA-256", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(
            [str(tmp), str(build), os.environ.get("LEAN_PATH", "")]))
        subprocess.run(["lean", "-j2", "-DwarningAsError=true", "-o", "Question.olean",
                        source.name], env=env, cwd=tmp, check=True)
        dump = tmp / "export.ndjson"
        with dump.open("wb") as f:
            subprocess.run(["leanexport", "Question", "--", "Question.answer"],
                           env=env, cwd=tmp, stdout=f, check=True)
        config = tmp / "check.json"
        config.write_text(json.dumps({
            "export_file_path": str(dump),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "nat_extension": True, "string_extension": True,
            "pp_declars": ["Question.answer"], "pp_to_stdout": True,
            "pp_options": {"proofs": False}, "print_success_message": True,
        }))
        result = subprocess.run(["nanoda_bin", str(config)], text=True, capture_output=True)
        report = result.stdout + result.stderr
        print(report, end="")
        result.check_returncode()
        if not re.search(r"(?m)^theorem Question\.answer(?=[.\s])", report):
            raise RuntimeError("Missing checked declaration")
        if not re.search(r"(?m)^Checked [0-9]+ declarations with no errors$", report):
            raise RuntimeError("Missing final report")

if __name__ == "__main__":
    main()
