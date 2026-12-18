"""Run with the computation directory as argument. Output CSV on stdout."""
import csv
import hashlib
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

def run(folder, target, repeats):
    cpp = folder / 'a377587_interval.cpp'
    if hashlib.sha256(cpp.read_bytes()).hexdigest() != '2582047fd1ac92e22ffa354d60d70de5644a3a6e014d538c98ff3bc9b53768c2':
        raise ValueError('baseline differs from the archived interval program')
    programs = []
    for mode, flags in [('generic', []), ('native', ['-march=native'])]:
        for variant in ('interval', 'replay'):
            path = target / (mode + '-' + variant)
            subprocess.run(['c++', '-std=c++17', '-O3', *flags, str(folder / ('a377587_' + variant + '.cpp')), '-o', path], check=True)
            programs.append(path)
    full = 1 << 33
    h = 9579717479644589
    inputs = [(1<<50,full,13), (4500000000000000,full,13), (h+1-full,full,13),
              (h-1,full,13), (h+1-full,full,14), (h+1-(1<<20),1<<20,13)]
    w = csv.writer(sys.stdout, lineterminator='\n')
    w.writerow(('low','width','k','round','program','seconds','hits'))
    for low, width, k in inputs:
        # Require equality of every byte of stdout, including the count line.
        times = {p: [] for p in programs}
        reference = None
        for i in range(repeats):
            for p in programs[i%4:] + programs[:i%4]:
                start = time.perf_counter()
                out = subprocess.check_output([p, str(low), str(low+width), str(k)])
                sec = time.perf_counter() - start
                if reference is None:
                    reference = out
                if out != reference:
                    raise ValueError((low,width,k,p,reference,out))
                times[p].append(sec)
                hits = ' '.join(line.split()[1] for line in out.decode().splitlines() if line.startswith('hit '))
                w.writerow((low,width,k,i+1,p.name,sec,hits))
                sys.stdout.flush()
        a,b,c,d = [statistics.median(times[p]) for p in programs]
        print(low,width,k, *(f'{x:.5f}' for x in (a,b,c,d,a/b,c/d)), file=sys.stderr, flush=True)

if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        run(Path(sys.argv[1]), Path(tmp), int(sys.argv[2]) if len(sys.argv)>2 else 5)
