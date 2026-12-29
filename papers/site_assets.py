"""Portable copies of the public research projects and the Hooley proof."""
from collections import defaultdict
from hashlib import sha256
from html import escape
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]


def read_manifest(folder, name='SHA256SUMS'):
    rows = {}
    for line in (folder / name).read_text(encoding='utf-8').splitlines():
        digest, sep, path = line.partition('  ')
        if (not sep or not re.fullmatch('[a-f0-9]{64}', digest)
                or not path or path in rows or Path(path).is_absolute()
                or '..' in Path(path).parts or '\\' in path):
            raise ValueError(f'Bad manifest line {line}')
        rows[path] = digest
    return rows


def checked(folder, name, digest):
    path = folder / name
    if path.resolve() != path or not path.is_file():
        raise ValueError(f'Expected a regular file: {path}')
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f'Refresh the source manifest before building: {name}')
    return data


def bundle(target):
    """Only verified, enumerated files. No .git, untracked files or prior site."""
    manifest = read_manifest(ROOT)
    roots = {'papers', 'paper', 'applications', 'A15', 'checks', 'search',
             'evidence', 'lean', 'README.md', 'REUSE.md', 'REPRODUCE.md',
             'METHODS.md', 'START.md', 'A377587.md', 'LICENSE', 'results.csv',
             'verify.py', '.gitignore'}
    names = sorted(n for n in manifest if n.split('/')[0] in roots)
    checks = ''.join(f'{manifest[n]}  {n}\n' for n in names).encode()
    with ZipFile(target, 'w', compression=ZIP_DEFLATED) as archive:
        for name in ['SHA256SUMS', *names]:
            data = checks if name == 'SHA256SUMS' else checked(ROOT, name, manifest[name])
            info = ZipInfo('research/' + name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            mode = 0o755 if name == 'papers/spare-tries/screens/simultaneous/replay.sh' else 0o644
            info.external_attr = (0o100000 | mode) << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=6)
    return set(names)


def proof_view(article, declarations):
    """Emit the exact Lean text, with links to the declarations in section 8."""
    folder = ROOT / 'papers/hooley'
    files = read_manifest(folder, 'lean.sha256')
    if len(files) != 109:
        raise ValueError('Expected the 109 modules of the published version')
    sources = {Path(f).stem: checked(folder, f, h).decode() for f, h in files.items()}
    extra = 'RootMeanSquare'
    sources[extra] = (ROOT / 'papers/hooley-checks/RootMeanSquare.lean').read_text()
    jumps = re.findall('href="proof.html#([^"]+)"', article)
    if len(jumps) != 18:
        raise ValueError('Section 8 has changed')
    starts = defaultdict(dict)
    for name in dict.fromkeys(jumps + declarations):
        namespace, local = name.rsplit('.', 1)
        pattern = re.compile(r'^(?:theorem|def) ' + re.escape(local) + r'\b', re.M)
        hits = [(mod, m.start()) for mod, text in sources.items()
                for m in pattern.finditer(text) if 'namespace ' + namespace + '\n' in text[:m.start()]]
        if len(hits) != 1:
            raise ValueError(f'Cannot resolve {name}: {hits}')
        module, start = hits[0]
        starts[module][start] = name
    order = ['Statement', 'Hooley', 'HooleyDistribution']
    order += sorted(set(sources) - {*order, extra}) + [extra]
    result = ['<p class="lead">All 109 Lean modules from the preprint, followed by a separate '
              'derivation of the root mean square. Use your browser’s search to find a name.</p>',
              '<nav class="actions"><a href="./#sec:formal">Proof guide</a>'
              '<a href="#Hooley.second_moment">Main theorem</a>'
              '<a href="#Hooley.distribution">Random model</a>'
              '<a href="hooley-sources.zip">Download proof</a></nav>',
              '<details id="modules"><summary>Browse modules</summary><ul class="modules">']
    for mod in order:
        result.append(f'<li><a href="#file-{mod}">{mod}</a></li>')
    result.append('</ul></details>')
    for mod in order:
        if mod == extra:
            result.append('<p class="eyebrow">Supplement · outside the archived proof</p>')
        text = sources[mod]
        pos = 0
        chunks = []
        for start, name in sorted(starts[mod].items()):
            end = text.index('\n', start)
            chunks.extend([escape(text[pos:start]),
                           f'<span id="{escape(name)}">{escape(text[start:end])}</span>'])
            pos = end
        chunks.append(escape(text[pos:]))
        code = ''.join(chunks)
        result.append(f'<section><h2 id="file-{mod}">{mod}.lean</h2>'
                      '<a href="#modules">Module list</a> · <a href="./#sec:formal">Back to paper</a>'
                      f'<pre tabindex="0"><code>{code}</code></pre></section>')
    return '\n'.join(result)
