"""Run after the base proof replay, with Lean 4.35.0 and Mathlib on LEAN_PATH."""
import os,sys,hashlib,subprocess,graphlib,re,tempfile,shutil
from pathlib import Path
base=Path(sys.argv[1]).resolve()
assert 'version 4.35.0,' in subprocess.check_output(['lean','--version'],text=True)
for manifest,root in [('base.sha256',base),('lean.sha256',Path('lean'))]:
 for line in Path(manifest).read_text().splitlines():
  digest,name=line.split()
  p=root/Path(name).name
  assert hashlib.sha256(p.read_bytes()).hexdigest()==digest,p
  if root==base:assert p.with_suffix('.olean').exists(),p
g=graphlib.TopologicalSorter()
for p in sorted(Path('lean').glob('*.lean')):
 t=p.read_text()
 assert not re.search(r'^\s*(?:unsafe |opaque |axiom )|\b(?:sorry|admit|native_decide)\b',t,re.M),p
 assert not (base/p.name).exists()
 g.add(p.stem,*(s for s in re.findall(r'^import (\w+)',t,re.M) if s!='Mathlib' and not (base/(s+'.olean')).exists()))
with tempfile.TemporaryDirectory() as tmp:
 env=dict(os.environ,LEAN_PATH=os.pathsep.join([tmp,str(base),os.environ.get('LEAN_PATH','')]))
 for n in g.static_order():
  shutil.copy('lean/'+n+'.lean',tmp)
  out=subprocess.run(['lean','-j2','-o',n+'.olean',n+'.lean'],cwd=tmp,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  print(n,out.returncode,flush=True)
  if out.returncode:print(out.stdout);out.check_returncode()
  for a in re.findall(r'depends on axioms: \[([^\]]*)\]',out.stdout):
   assert set(a.split(', '))<={'propext','Classical.choice','Quot.sound'}
  if n=='Result':
   print(out.stdout)
   assert "'Mesh.Certificate.result' depends on axioms: [propext, Classical.choice, Quot.sound]" in out.stdout
