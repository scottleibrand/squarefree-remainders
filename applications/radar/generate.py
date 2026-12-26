from pathlib import Path
import itertools as it
from contextlib import redirect_stdout
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent/'triangle'))
import verify
with redirect_stdout(sys.stderr):K,C=verify.table()
assert K==384
with open('Charges.lean','w') as file:
 def out(s):print(s,file=file)
 out("""import Base
namespace Radar
abbrev Row := Fin 32
def digit (w : Row) (i : Fin 5) : Bool := w.val.testBit i.val
def ok (w : Row) : Bool :=
  digit w 0 || digit w 1 || ((digit w 2 || digit w 3) && (digit w 2 || digit w 4) && (digit w 3 || digit w 4))
def wt (w : Row) : ℤ := """+' + '.join(f'(if digit w {i} then 1 else 0)' for i in range(5)))
 for i,j in verify.pairs:
  out(f'def a{i}{j} : Array Int := #['+','.join(str(C[i,j,x,y]) for x in range(32) for y in range(32))+']')
  out(f'def c{i}{j} (x y : Row) := a{i}{j}[32*x.val+y.val]?.getD 0')
 out("""def allRows (p : Row → Bool) := (List.range 32).all fun i => p (Fin.ofNat 32 i)
theorem useRow {p : Row → Bool} (h : allRows p = true) (w : Row) : p w = true := by
  have t := List.all_eq_true.mp h w.val (List.mem_range.mpr w.isLt)
  simpa using t""")
 for rev in [False,True]:
  name='reverseTest' if rev else 'forwardTest'
  out('def '+name+(' (b : Bool)' if rev else '')+' : Bool :=')
  for i in range(5):
   cond=[f'ok x{i}']+([f'(digit x{i} {i} == b)'] if rev else [f'(digit x{i} {j} == digit x{j} {i})' for j in range(i)])
   out(f'  allRows fun x{i} => !('+' && '.join(cond)+') ||')
  expr=' + '.join(f'c{i}{j} x{j} x{i}' if rev else f'c{i}{j} x{i} x{j}' for i,j in verify.pairs)
  out('  decide ('+expr+(' ≥ 0)' if rev else ' ≤ 384 * (3 * (wt x0 + wt x1 + wt x2 + wt x3 + wt x4) - 25))'))
  if rev:out('theorem reverseChecked : ∀ b, reverseTest b = true := by native_decide')
  else:out('theorem forwardChecked : forwardTest = true := by native_decide')
 out('end Radar')
