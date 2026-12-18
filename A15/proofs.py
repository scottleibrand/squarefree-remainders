"""Generate explicit Lean proofs of all needed successes and the terminal failure."""
import csv,os,sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'lean'))
from special import extra,consequences
from generate import File
from verify import T
os.chdir(base)
def generate(rows,out):
    out.mkdir(exist_ok=True)
    os.chdir(out)
    terminal=next((int(r['n']) for r in rows if not int(r['success_or_zero'])),T)
    good=[r for r in rows if int(r['n'])<terminal]
    nspecial=extra(File,good)
    names=[]
    for j in range(0,len(good),24):
        group=good[j:j+24]
        name=f'Check15b{j//24}'
        names.append(name)
        f=File(name,'Extra')
        ns=[]
        for row in group:
            n=int(row['n']);e=int(row['success_or_zero'])
            ns.append(n)
            proof=f.success(n,e,list(map(int,row['factors_or_square_bases'].split())))
            cert=f'⟨{e}, by decide, by decide, by decide, {proof}⟩'
            term='Or.inl '+cert if e<=14 else 'Or.inr ⟨'+cert+', by decide +kernel⟩'
            f.write(f'theorem item{n} : Extra.Classified {n} :=\n  {term}')
        f.write(f'def entries : List ℕ := {ns}')
        f.write('theorem checked : Safe Extra.Classified entries :=\n  '+'\n  '.join(f'cons item{n} (' for n in ns)+'nil'+')'*len(ns))
        f.close()
    with open('Minimum15.lean','w') as out_file:
        def emit(s):print(s,file=out_file)
        emit('import Next')
        for name in names:emit('import '+name)
        emit('namespace Sieve.Finish\nset_option maxRecDepth 100000\nset_option maxHeartbeats 20000000')
        emit(f'abbrev upper15 : ℕ := {terminal}')
        emit('def cleared15 : List ℕ := '+(' ++ '.join(n+'.entries' for n in names) or '[]'))
        proof='nil'
        if names:
            proof=names[0]+'.checked'
            for n in names[1:]:proof=f'join ({proof}) {n}.checked'
        emit('theorem classified : Safe Extra.Classified cleared15 := '+proof)
        emit('theorem safe15 : Safe (Certify.Good 15) cleared15 := fun n h => Extra.clear (classified n h)')
        emit('theorem end15 : upper15 ∈ failures 15 := by')
        if terminal==T:emit('  exact nextWitness')
        else:
            qs=list(map(int,rows[len(good)]['factors_or_square_bases'].split()))
            emit('  refine ⟨by decide, by decide, ?_⟩')
            emit('  rintro ⟨i, hi, hj, _, hs⟩')
            emit('  have hh := Nat.squarefree_iff_prime_squarefree.mp hs')
            emit('  have h : '+' ∨ '.join(f'i = {i}' for i in range(1,16))+' := by omega')
            emit('  rcases h with '+' | '.join(['rfl']*15))
            for q in qs:emit(f'  · exact hh {q} (by norm_num) (by decide +kernel)')
        emit('def MoreCoverage : Prop := ∀ n ∈ failures 14, N < n → n < upper15 → n ∈ cleared15')
        emit('theorem minimum15 (old : Census14) (more : MoreCoverage) : IsLeast (failures 15) upper15 :=\n  ⟨end15, fun _ hn => extend14 old cleared15 upper15 more safe15 _ hn⟩')
        consequences(emit,nspecial)
        emit('end Sieve.Finish\n#print axioms Sieve.Finish.end15\n#print axioms Sieve.Finish.minimum15')
    Path('modules.txt').write_text('\n'.join(['Next','Extra']+names+['Minimum15'])+'\n')
if __name__=='__main__':
    with (base/'candidates.csv').open() as f:generate(list(csv.DictReader(f)),base/'lean')
