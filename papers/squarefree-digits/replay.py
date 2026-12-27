"""Run with lake env python3 replay.py in the release directory."""
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile
from zipfile import ZipFile

root = Path(__file__).resolve().parent
jobs = max(1, int(os.environ.get('LEAN_JOBS', '2')))
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp)
    with ZipFile(root / 'LeanSources.zip') as archive:
        for name in archive.namelist():
            if not re.fullmatch(r'\w+\.lean', name):
                raise ValueError(name)
            (source / name).write_bytes(archive.read(name))
    for p in (root / 'statements').glob('*.lean'):
        if p.read_bytes() != (source / p.name).read_bytes():
            raise ValueError(p)
    files = {p.stem: p for p in source.glob('*.lean')}
    deps = {m: set(re.findall(r'^\s*(?:public )?import\s+([\w.]+)', p.read_text(), re.M)) & files.keys()
            for m, p in files.items()}
    env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ['LEAN_PATH'])

    def check(m):
        return subprocess.check_output(
            ['lean', '-j1', '-DwarningAsError=true', '-R', tmp,
             '-o', source / (m + '.olean'), files[m]], env=env, text=True)

    reports = Counter()
    done, running = set(), {}
    with ThreadPoolExecutor(jobs) as pool:
        while len(done) < len(files):
            for m in sorted(files.keys() - done - running.keys()):
                if len(running) >= jobs:
                    break
                if deps[m] <= done:
                    running[m] = pool.submit(check, m)
            if not running:
                raise RuntimeError('import cycle')
            wait(running.values(), return_when=FIRST_COMPLETED)
            for m, task in list(running.items()):
                if task.done():
                    reports.update(task.result().splitlines())
                    done.add(m)
                    del running[m]
                    print(len(done), m, flush=True)
    expected = Counter((root / 'Replay.txt').read_text().splitlines())
    if len(done) != 125 or reports != expected:
        raise SystemExit(f'Missing: {expected - reports}\nExtra: {reports - expected}')
    print(f'{len(done)} modules and {sum(reports.values())} reports matched.')
