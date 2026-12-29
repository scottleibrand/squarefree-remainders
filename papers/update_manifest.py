"""Refresh SHA256SUMS from the Git index, excluding the manifest itself."""
from hashlib import sha256
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    files = subprocess.check_output(['git', 'ls-files', '-z', '--stage'], cwd=ROOT)
    entries = {}
    for row in files.decode().split('\0'):
        if not row:
            continue
        fields, name = row.split('\t',1)
        mode, _, stage = fields.split()
        if name == 'SHA256SUMS':
            continue
        if (stage != '0' or mode not in ('100644','100755') or
                any(c in name for c in '\n\r\\')):
            raise SystemExit('Unresolved or unsupported path ' + name)
        entries[name] = mode
    if 'papers/index.json' not in entries:
        raise SystemExit('Expected the research repository')
    # Read the index to exclude any unstaged changes and local work files.
    with subprocess.Popen(['git','cat-file','--batch'], cwd=ROOT,
                          stdout=subprocess.PIPE, stdin=subprocess.PIPE) as git:
        output = []
        for name in sorted(entries):
            git.stdin.write((':'+name+'\n').encode())
            git.stdin.flush()
            info = git.stdout.readline().split()
            if len(info) != 3 or info[1] != b'blob':
                raise SystemExit('Expected an indexed blob for ' + name)
            data = git.stdout.read(int(info[2]))
            if len(data) != int(info[2]) or git.stdout.read(1) != b'\n':
                raise SystemExit('Incomplete read for ' + name)
            output.append(sha256(data).hexdigest()+'  '+name+'\n')
        git.stdin.close()
        if git.wait():
            raise SystemExit('Reading the index failed')
    (ROOT/'SHA256SUMS').write_bytes(''.join(output).encode())


if __name__ == '__main__':
    main()
