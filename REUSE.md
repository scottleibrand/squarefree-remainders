# Finding and reusing a result

Start with the [catalog](papers/README.md) or fetch [index.json](https://raw.githubusercontent.com/scottleibrand/squarefree-remainders/main/papers/index.json). Paths in that JSON are relative to papers/. Each entry has a stable id, search terms, summary, scope, source files, declarations, instructions and related ids. For [entries hosted on Zenodo](papers/zenodo.md), `hosting` is `zenodo`, the local source and declaration lists are empty, and `doi_url` leads to the deposited files. Related ids describe mathematical connections. For exact build dependencies use the imports and manifest in each project.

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

## Read or mirror the collection

[The catalog](https://scottleibrand.github.io/squarefree-remainders/) has one stable URL per result. The [Hooley preprint](https://scottleibrand.github.io/squarefree-remainders/hooley/) includes a full HTML edition with native MathML and a searchable proof viewer. A modern browser can display it without a script, login, third-party font or network request for the equations. The PDF remains the version of record for typesetting.

The [research archive](https://scottleibrand.github.io/squarefree-remainders/research-sources.zip) contains the public research inputs and the site builder under `research/`. It excludes Git history, the blog, local work files and generated site output. It includes project-specific notices, archives, checksums, proof sources and the searchable catalog. Lean, Mathlib caches, compilers and some external datasets require separate installation. For just the Hooley paper use the [smaller corrected archive](https://scottleibrand.github.io/squarefree-remainders/hooley/hooley-sources.zip) and [its checksums](https://scottleibrand.github.io/squarefree-remainders/hooley/SHA256SUMS).

Download the site [checksums](https://scottleibrand.github.io/squarefree-remainders/SHA256SUMS) beside the ZIP. For an independent comparison, use the entry for `docs/research-sources.zip` in a pinned repository manifest. A checksum from the same host detects corruption, but does not authenticate its publisher.

```sh
grep '  research-sources.zip$' SHA256SUMS | sha256sum -c -
unzip research-sources.zip
cd research
sha256sum -c --quiet SHA256SUMS
python3 papers/build_catalog.py --out ../public --base-url https://example.org/notes/
python3 papers/test_catalog.py --out ../public --base-url https://example.org/notes/
(cd ../public && sha256sum --quiet -c SHA256SUMS)
```

Replace the example URL with the intended public location before building. Python 3.9+ with the standard library suffices. Use a new or empty directory for a custom output. Serve its contents unchanged under that path, including PDF files, archives, `index.json`, citation downloads and `sitemap.xml`. Enable `index.html` for directories and redirect paths such as `/notes/hooley` to `/notes/hooley/`. A path that does not exist should return HTTP 404. Use UTF-8 for text. Verify PDF and ZIP MIME types and make sure the host permits search crawlers. If you control an old host, preserve its paths or redirect them individually. Rebuilding rewrites canonical URLs and scholarly metadata. External sources, previously printed URLs and DOIs retain their original destinations.

The checkout can also be served directly from `docs/` at the original site URL. For a local check run `python3 -m http.server --bind 127.0.0.1 --directory docs 8000` and open `http://127.0.0.1:8000/hooley/`. The generator uses relative navigation links and absolute metadata. A deployment file manifest covers every generated file except itself. ZIP compression bytes can vary by zlib version. The in-archive source manifest is independent of the compressor.

## Maintaining the catalog

Keep existing IDs and URL slugs in [papers/index.json](papers/index.json). Use the deposited title and date in the citation block. Check authors against the actual byline or registration. A note without an attributed byline stays searchable without inferred authorship. Each local PDF belongs in its article’s directory. Compare any new references to the actual source and resolve the identifiers before adding them. Structured metadata supports discovery, with no guarantee of indexing.

Stage the intended source edits, including new inputs, before rebuilding. The ZIP builder only reads research paths in the checksum manifest. It rejects modified inputs with stale hashes. The manifest script reads Git’s index and never stages files. Review the staged paths before publishing. In a clean full checkout use

```sh
python3 papers/update_manifest.py
python3 papers/build_catalog.py
python3 papers/test_catalog.py
git add docs
python3 papers/update_manifest.py
git add SHA256SUMS
git diff --cached --check
sha256sum --quiet -c SHA256SUMS
```

The checked-in HTML fragment comes from the frozen TeX, with TeX’s own labels and equation numbers. To check the conversion separately, use Python 3.10+, lxml, Pandoc 3.1 and the paper’s pdfLaTeX dependencies. Run `python3 papers/render_hooley.py --check`. Omit `--check` only when intentionally regenerating the reading copy. Preserve version-specific artifacts and their checksums.
