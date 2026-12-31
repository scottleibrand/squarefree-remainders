"""From a Mathlib lake environment run python3 replay.py MATHLIB_CHECKOUT PNT_CHECKOUT."""
import argparse
import concurrent.futures as cf
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = '56a005855ea17e0b0958f73ec801ae140b0a1679'
TARGETS = ('threeDivisorLaw', 'measuredLimit', 'positiveTerms',
           'coefficientRanges', 'beyondPowers', 'rootUnique')
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice', 'choice'}


def prepare(src, pnt):
    sp.run([sys.executable, HERE/'prepare-pnt.py', pnt, src], check=True)
    for f in (HERE/'lean').glob('*.lean'):
        (src/f.name).write_bytes(f.read_bytes())
    inputs = {}
    graph = TopologicalSorter()
    for line in (HERE/'inputs.sha256').read_text().splitlines():
        digest, rel = line.split()
        mod = rel[:-5].replace('/', '.')
        raw = (src/rel).read_bytes()
        if mod in inputs or hashlib.sha256(raw).hexdigest() != digest:
            raise ValueError(rel)
        text = raw.decode()
        if re.search(r'\b(sorry|axiom|admit|native_decide|sorryAx|unsafe|implemented_by)\b', text):
            raise ValueError('unexpected keyword in '+rel)
        imports = re.findall(r'^(?:(?:public|meta|private) )*import (\S+)', text, re.M)
        local = [m for m in imports if not m.startswith(('Mathlib.', 'Batteries.', 'Lean.', 'Std.', 'Init.'))]
        if not set(local).issubset(inputs):
            raise ValueError((mod, set(local)-inputs.keys()))
        graph.add(mod, *local)
        inputs[mod] = rel
    if len(inputs) != 463 or set(inputs.values()) != {p.relative_to(src).as_posix() for p in src.rglob('*.lean')}:
        raise ValueError('unexpected input set')
    print(len(inputs), 'hashed Lean inputs', flush=True)
    graph.prepare()
    return inputs, graph


def audit(text):
    if 'sorryAx' in text or 'uses ' + chr(96) + 'sorry' + chr(96) in text:
        raise ValueError('placeholder')
    for line in text.splitlines():
        if 'depends on axioms:' in line:
            names = line.split('depends on axioms: ')[1].strip('[]').split(', ')
            if not set(names).issubset(ALLOWED):
                raise ValueError(line)


def build(src, inputs, graph, jobs):
    env = os.environ.copy()
    env['LEAN_PATH'] = str(src)+os.pathsep+env['LEAN_PATH']

    def compile_one(module):
        rel = inputs[module]
        proc = sp.run(['lean', '-j1', '-o', rel[:-5]+'.olean', rel], env=env, cwd=src,
                      text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
        if proc.returncode:
            raise ValueError(proc.stdout)
        audit(proc.stdout)
        return module, proc.stdout

    with cf.ThreadPoolExecutor(jobs) as pool:
        todo, done = set(), {}
        while graph.is_active():
            todo.update(pool.submit(compile_one, m) for m in graph.get_ready())
            ready, todo = cf.wait(todo, return_when=cf.FIRST_COMPLETED)
            for job in ready:
                name, done_text = job.result()
                print(name, flush=True)
                done[name] = done_text
                graph.done(name)
    for name in TARGETS:
        if "'TripleCount."+name+"' depends on axioms:" not in done['TripleRelease']:
            raise ValueError('missing axiom report for '+name)
    for name in ('uniformBand', 'decimalIntervals', 'Endpoint.expansion'):
        if "'TripleCount."+name+"' depends on axioms:" not in done['TriplePaper']:
            raise ValueError('missing axiom report for '+name)
    for name in ('threeDivisorRemainder','measuredError'):
        if f"'TripleCount.{name}' depends on axioms:" not in done['ReleaseSharp']:
            raise ValueError(name)
    print(done['ReleaseSharp'], end='')
    print(done['TriplePaper'], end='')
    print(done['TripleRelease'], end='')
    print('Lean verified all', len(done), 'modules.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mathlib', type=Path)
    parser.add_argument('pnt', type=Path)
    parser.add_argument('--jobs', type=int, default=3)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument('--inputs-only', action='store_true', help='check the sources without compiling')
    flags.add_argument('--kernel', action='store_true', help='also use leanexport and nanoda_bin')
    args = parser.parse_args()
    version = sp.check_output(['lean','--version'], text=True).strip()
    if 'version 4.35.0,' not in version:
        raise ValueError(version)
    if sp.check_output(['git','-C',args.mathlib,'rev-parse','HEAD'],text=True).strip() != MATHLIB:
        raise ValueError('incorrect Mathlib revision')
    print(version, 'Mathlib', MATHLIB, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp)
        inputs, graph = prepare(src, args.pnt.resolve())
        if not args.inputs_only:
            build(src, inputs, graph, args.jobs)
            if args.kernel:
                sp.run([sys.executable, HERE/'kernel.py', src], check=True)


if __name__ == '__main__':
    main()
