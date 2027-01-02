#!/usr/bin/env python3
"""Check the shrinking-window files with the published Hooley replay rules."""
import argparse
import filecmp
import graphlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "papers" / "hooley"
REPLAY = runpy.run_path(str(BASE / "replay.py"))
TARGETS = {
    "compare", "floor_limit", "lower", "transfer", "slow", "join", "signed",
    "root_bound", "sharp", "noise_upper", "via_noise", "drift", "osc_cost",
    "move", "tails", "from_bands", "annulus", "osc_flat", "power", "powers",
    "symbol_bound", "fourier", "of_arithmetic", "pilot", "divisor_pairs", "strip",
}


def check(folder, base):
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise ValueError(version)
    print(version, flush=True)
    for src in (BASE / "lean").glob("*.lean"):
        if not filecmp.cmp(src, base / src.name, shallow=False):
            raise ValueError(f"Different Hooley source for {src.name}")
        if not (base / src.with_suffix(".olean").name).is_file():
            raise ValueError(f"Missing object for {src.name}")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(base), os.environ.get("LEAN_PATH", "")])
    graph = {}
    for path in sorted(HERE.glob("Shrink*.lean")):
        source = path.read_text()
        if re.search(r"(?m)^\s*(?:unsafe\s+)?(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b", source):
            raise ValueError(f"Unexpected declaration or proof command in {path.name}")
        graph[path.stem] = REPLAY["imports"](source) - {"Hooley"}
        shutil.copyfile(path, folder / path.name)
    if len(graph) != 13 or set().union(*graph.values()) - graph.keys():
        raise ValueError("Unexpected source set or import")
    seen = set()
    for name in graphlib.TopologicalSorter(graph).static_order():
        report = REPLAY["run_module"](folder, name)
        print(f"Checked {name}.lean", flush=True)
        print(report, end="", flush=True)
        seen.update(re.findall(r"^'Shrink\.([^']+)' depends on axioms:", report, re.M))
    if seen != TARGETS:
        raise ValueError(f"Unexpected or missing axiom reports: {seen ^ TARGETS}")
    print(f"Passed {len(graph)} extension modules and {len(seen)} standard-axiom checks.")


def kernel(folder):
    """Recheck all 26 proof terms and their transitive dependencies in Nanoda."""
    targets = ["Shrink." + name for name in sorted(TARGETS)]
    export = folder / "proof.ndjson"
    config = folder / "proof.json"
    env = dict(os.environ, LEAN_PATH=str(folder) + os.pathsep + os.environ["LEAN_PATH"])
    with export.open("wb") as out:
        subprocess.run(["leanexport", "ShrinkStrip", "--", *targets], stdout=out, env=env, check=True)
    config.write_text(json.dumps({
        "export_file_path": str(export),
        "permitted_axioms": sorted(REPLAY["ELIGIBLE"]),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True, "string_extension": True,
        "pp_declars": targets, "pp_to_stdout": True, "pp_options": {"proofs": False},
        "print_success_message": True,
    }))
    result = subprocess.run(["nanoda_bin", str(config)], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    ok = re.search(r"(?m)^Checked [0-9]+ declarations with no errors$", result.stdout)
    if result.returncode or not ok:
        raise RuntimeError(result.stdout)
    for target in targets:
        if not re.search(r"(?m)^theorem " + re.escape(target) + r"(?=[.\s])", result.stdout):
            raise ValueError(f"Missing checked theorem {target}")
    print(f"Nanoda confirmed all {len(targets)} targets. {ok.group(0)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, help="trust objects from a previous Hooley replay --build-dir")
    parser.add_argument("--kernel", action="store_true", help="also check proof terms with Nanoda")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        if args.base is None:
            base = root / "hooley"
            subprocess.run([sys.executable, BASE / "replay.py", "--build-dir", base], check=True)
        else:
            base = args.base.resolve()
            print("Reusing compiled Hooley objects after source comparison.", flush=True)
        check(root, base)
        if args.kernel:
            kernel(root)
