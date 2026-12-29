#!/usr/bin/env python3
"""Replay every local Lean module from source in a fresh temporary directory."""
from __future__ import annotations

import argparse
import concurrent.futures
from contextlib import nullcontext
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ELIGIBLE = frozenset({"propext", "Quot.sound", "Classical.choice"})
AXIOMS = re.compile(r"'.+' depends on axioms: \[([^\]]*)\]")


def imports(text: str) -> set[str]:
    found = re.findall(r"(?m)^import\s+([^\n]+)", text)
    modules = {s for line in found for s in line.split("--")[0].split()}
    return {s for s in modules if not s.startswith("Mathlib.")}


def run_module(directory: Path, name: str) -> str:
    src = Path(name.replace(".", "/") + ".lean")
    # Only upstream style warnings in the specifically named modules.
    exceptions = {'Rigidity.MarginalState': ['unusedTactic'], 'Rigidity.SharpBetaParameters': ['unusedTactic', 'unreachableTactic'], 'Rigidity.PriceCut': ['unusedVariables'], 'Rigidity.SharpAssembly': ['unusedSimpArgs']}
    lint = ["-Dlinter."+s+"=false" for s in exceptions.get(name, [])]
    result = subprocess.run(
        ["lean", "-j2", *lint, "-DwarningAsError=true", "-o", src.with_suffix(".olean"), src],
        cwd=directory, text=True, capture_output=True,
        env=dict(os.environ, LEAN_PATH=os.pathsep.join([str(directory), os.environ.get("LEAN_PATH", "")])),
    )
    report = result.stdout + result.stderr
    if result.returncode or "sorryAx" in report:
        raise RuntimeError(f"{name} failed\n{report}")
    for line in report.splitlines():
        match = AXIOMS.fullmatch(line)
        if match is None or set(match.group(1).split(", ")) - ELIGIBLE:
            raise RuntimeError(f"Unexpected compiler output for {name}\n{report}")
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=2, help="number of concurrent modules")
    parser.add_argument("--build-dir", type=Path, help="retain compiled modules in a new directory")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("use one or more workers")
    if args.build_dir is not None:
        args.build_dir.mkdir(parents=True, exist_ok=False)
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if "version 4.35.0," not in version:
        raise RuntimeError("Expected Lean 4.35.0, found " + version)
    print(version, flush=True)
    sources = {".".join(p.relative_to(HERE / "lean").with_suffix("").parts): p.read_text() for p in sorted((HERE / "lean").rglob("*.lean"))}
    graph = {name: imports(source) for name, source in sources.items()}
    missing = set().union(*graph.values()) - set(sources)
    if missing or not sources:
        raise ValueError(f"Missing sources: {missing}")
    for name, source in sources.items():
        if re.search(r"(?m)^\s*(?:unsafe\s+)?(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide)\b", source):
            raise ValueError("Unexpected declaration or proof command in " + name)
    reports: dict[str, str] = {}
    work = nullcontext(args.build_dir) if args.build_dir is not None else tempfile.TemporaryDirectory()
    with work as tmp, concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        folder = Path(tmp).resolve()
        for name, source in sources.items():
            src = folder / (name.replace(".", "/") + ".lean")
            src.parent.mkdir(exist_ok=True, parents=True)
            src.write_text(source)
        todo = graphlib.TopologicalSorter(graph)
        todo.prepare()
        running = {}
        while todo.is_active():
            for name in sorted(todo.get_ready()):
                running[pool.submit(run_module, folder, name)] = name
            done, _ = concurrent.futures.wait(running, return_when=concurrent.futures.FIRST_COMPLETED)
            for task in done:
                name = running.pop(task)
                reports[name] = task.result()
                todo.done(name)
                if os.isatty(2):
                    print(f"Checked {len(reports)}/{len(sources)}  {name}", file=os.sys.stderr)
    for name in sorted(reports):
        print(f"Checked {name}.lean")
        print(reports[name], end="")
    all_logs = "".join(reports.values())
    for target in (HERE / "audit.txt").read_text().splitlines():
        if not target or f"'{target}' depends on axioms:" not in all_logs:
            raise ValueError(f"Missing axiom audit for {target!r}")
    print(f"Passed {len(sources)} modules in a fresh directory. Only the standard axioms occurred.")


if __name__ == "__main__":
    main()
