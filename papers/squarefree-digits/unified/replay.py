"""Use lake env python3 replay.py from a project with pinned Mathlib."""
from pathlib import Path
import os,sys,subprocess as sp,re,concurrent.futures as cf,hashlib,time,functools
P=Path
out=P('compiled');out.mkdir(exist_ok=True)
logs=P('reports');logs.mkdir(exist_ok=True)
os.environ['LEAN_PATH']=str(out.resolve())+os.pathsep+os.environ.get('LEAN_PATH','')
assert '4.34.1' in sp.check_output(['lean','--version'],text=True)
src={};deps={};after={}
def locate(m):return P('upstream/lean' if m.startswith('OAI.') else 'local')/(m.replace('.','/')+'.lean')
def collect(m):
 if m in src:return
 p=locate(m)
 if not p.is_file():
  if m=='Lean' or m.startswith(('Mathlib.','Lean.','Std.')):return
  raise RuntimeError(m)
 src[m]=p
 items=re.findall(r'^(?:(?:public|meta|private) +)*import +(?:all +)?([a-zA-Z0-9_.]+)',p.read_text(),re.M)
 for item in items:collect(item)
 deps[m]={i for i in items if i in src}
 after.setdefault(m,set())
 for i in deps[m]:after[i].add(m)
collect('UnifiedDigits')
@functools.lru_cache(None)
def distance(m):return 1+max((distance(c) for c in after[m]),default=0)
@functools.lru_cache(None)
def fingerprint(m):
 return hashlib.sha256(src[m].read_bytes()+''.join(fingerprint(i) for i in sorted(deps[m])).encode()).hexdigest()
def obj(m):return out/(m.replace('.','/')+'.olean')
def stamp(m):return logs/(m+'.hash')
def valid(m):return obj(m).exists() and stamp(m).exists() and stamp(m).read_text()==fingerprint(m)
def compile_one(m):
 up=m.startswith('OAI.')
 p=obj(m);p.parent.mkdir(exist_ok=True,parents=True)
 flags=['-DautoImplicit=false'] if up else []
 path=logs/(m+'.txt')
 stamp(m).unlink(missing_ok=True)
 with path.open('w') as f:
  res=sp.run(['lean','-j1',*flags,'-R','upstream/lean' if up else 'local','-o',p,src[m]],stdout=f,stderr=sp.STDOUT)
 if res.returncode:return False
 stamp(m).write_text(fingerprint(m))
 return True
done={m for m in deps if valid(m)}
jobs=int(os.getenv('JOBS','5'))
print('modules',len(src),'upstream',sum(m.startswith('OAI.') for m in src),'depth',max(map(distance,src)),'cached',len(done),flush=True)
running={};failed=set()
with cf.ThreadPoolExecutor(jobs) as pool:
 while len(done)<len(src):
  can=[m for m in src if m not in done and m not in failed and m not in running and deps[m]<=done]
  can.sort(key=lambda m:(-distance(m),m))
  if can and not any(not m.startswith('OAI.') for m in running):
   local=next((m for m in can if not m.startswith('OAI.')),None)
   if local:can.remove(local);can.insert(0,local)
  for m in can[:jobs-len(running)]:running[m]=pool.submit(compile_one,m)
  if not running:break
  cf.wait(running.values(),return_when=cf.FIRST_COMPLETED)
  for m,f in list(running.items()):
   if not f.done():continue
   del running[m]
   if f.result():done.add(m);print(len(done),time.strftime('%H:%M:%S'),m,flush=True)
   else:failed.add(m);print('FAILED',m,flush=True)
if len(done)!=len(src):sys.exit('failed '+str(sorted(failed)))
print((logs/'UnifiedDigits.txt').read_text())
report=(logs/'UnifiedDigits.txt').read_text()
expected={'Preset.Filling.'+n for n in ('height_input','squarefree_digits','half_prescribed','count_completions')}
expected.add('OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc')
found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",report)
if len(src)!=994 or len(found)!=5 or {n for n,_ in found}!=expected:
 raise SystemExit('Unexpected module count or incomplete axiom reports')
for name,axioms in found:
 if set(axioms.replace(' ','').replace('\n','').split(','))!={'propext','Classical.choice','Quot.sound'}:
  raise SystemExit('Unexpected axioms for '+name)
print('PASS 994 modules and five axiom checks')
