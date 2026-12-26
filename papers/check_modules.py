"""Verify the searchable copies. Pass --write to regenerate from checked archives."""
from pathlib import Path
from zipfile import ZipFile
import hashlib, json, re, sys

root = Path(__file__).resolve().parent
out = root / 'modules'
write = sys.argv[1:] == ['--write']
archives = sorted(root.rglob('*Counts.zip'))
index = {}
if write:
    out.mkdir(exist_ok=True)
for archive in archives:
    project = archive.stem
    log = archive.with_name(project.removesuffix('Counts') + 'Clean.txt')
    if hashlib.sha256(archive.read_bytes()).hexdigest() != log.read_text().split()[0]:
        raise ValueError(archive)
    with ZipFile(archive) as z:
        for module in z.read(project + '/modules').decode().splitlines():
            if not re.fullmatch(r'[A-Za-z0-9_]+', module):
                raise ValueError(module)
            name = module + '.lean'
            data = z.read(project + '/lean/' + name)
            target = out / name
            if write and name not in index:
                target.write_bytes(data)
            if target.read_bytes() != data:
                raise ValueError(target)
            entry = index.setdefault(name, dict(sha256=hashlib.sha256(data).hexdigest(),
                imports=re.findall(r'^import\s+(\S+)', data.decode(), re.M), archives=[]))
            entry['archives'].append(archive.relative_to(root).as_posix())
if set(index) != {p.name for p in out.glob('*.lean')} or not index:
    raise ValueError('Module list differs')
mapping = out / 'index.json'
if write:
    mapping.write_text(json.dumps(index, sort_keys=True, indent=2) + '\n')
if json.loads(mapping.read_text()) != index:
    raise ValueError(mapping)
print(len(index), 'distinct modules from', len(archives), 'verified archives')
