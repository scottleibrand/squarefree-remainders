# Finding and reusing a result

Start with the [catalog](papers/README.md) or fetch [index.json](https://raw.githubusercontent.com/scottleibrand/squarefree-remainders/main/papers/index.json). Paths in that JSON are relative to papers/. Each entry has a stable id, search terms, summary, scope, source files, declarations, instructions and related ids. Related ids describe mathematical connections. For exact build dependencies use the imports and manifest in each project.

## Find a theorem

Run this from the repository root with Python 3. Replace the search term with a topic, declaration or exponent.

```sh
python3 - '5/8' <<'PY'
import json, sys
from pathlib import Path
for e in json.loads(Path('papers/index.json').read_text()):
    if sys.argv[1].casefold() in json.dumps(e, ensure_ascii=False).casefold():
        print(e['id'], e['title'], e['scope'], e['declarations'], e['instructions'])
PY
```

For example, [PairSeries.prefixes](papers/modules/PairSeriesInitial.lean) allows a separate cutoff. Read the definitions of the counts and the order of the quantifiers. For fixed differences see [the 36/65 result](papers/squarefree-pairs/). For many small shifts see [the tuple statement](papers/squarefree-tuples/TupleQuestion.lean). For widely separated centers and arbitrary bounded scores see [PairFull.general](papers/modules/PairFullCompare.lean).

## Check and reuse the proof

1. Follow the entry's instructions. Use the specified toolchain and Mathlib version in an isolated project. For archived projects, extract one original archive into a clean directory. Run its replay script there.
2. The [module map](papers/modules/index.json) associates each searchable source with its original ZIPs, SHA-256 and direct imports. Run `python3 papers/check_modules.py` to compare the reading copies with their archives. These files overlap across projects. Combining projects can duplicate declarations.
3. Inspect the theorem type, definitions and assumptions in the chosen project. Use Lean's `#check` and `#print axioms` on the exact declaration. The [search result](A15/README.md) requires separate coverage evidence for minimality. The [radar note](applications/radar/) documents compiler-dependent finite checks. The [Aachen results](applications/aachen/) use schedules, bounds and executable checks.
4. Cite the paper's version DOI where available, and pin the Git commit and theorem name for reproducible use. Preserve notices and check the license in the individual project.

## Conventions that matter

[OEIS A377587](https://oeis.org/A377587) starts at 2. The [exception count](papers/erdos-transfer/) allows subtraction of 1. That note compares the latter with simultaneous tests on sums of distinct powers starting at 2. A density or power saving can still allow individual exceptions.

## Maintaining the catalog

Each entry in [papers/index.json](papers/index.json) has a permanent page URL. Keep published paths stable. Run `python3 papers/build_catalog.py` from the repository root after editing the index. The script validates local paths and renders the GitHub Pages directory in `docs/`. Update the root SHA256SUMS after staging generated files. Keep version-specific links in published notes pinned to the corresponding snapshot.
