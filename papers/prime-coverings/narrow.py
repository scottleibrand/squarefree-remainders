"""Build a local copy of Defs with fewer imports and unchanged theorem bodies."""
from pathlib import Path

src = Path("Hughes/Defs.lean").read_text()
dest = "/- Local build with the imports narrowed. See Hughes/LICENSE. -/\n" + src
for before, after in [
    ("import GoldbachResidueCoverings.Cert53\n", ""),
    ("public import Mathlib.Data.Finset.Interval\n", ""),
    ("import Mathlib.Tactic\n", "import Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.SplitIfs\n"),
]:
    if dest.count(before) != 1:
        raise ValueError("unexpected version of Defs")
    dest = dest.replace(before, after)
if dest[dest.index('/-!'):] != src[src.index('/-!'):]:
    raise ValueError("modified declarations")
Path("build/Defs.lean").write_text(dest)
