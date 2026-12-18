from generate import File,ROOT
import csv
f=File('Construct')
for row in csv.DictReader((ROOT/'search/construct/examples.csv').open()):
    n=int(row['n']);e=int(row['first_success'])
    qs=list(map(int,row['square_divisors_bases_from_zero'].split()))
    ps=list(map(int,row['prime_factors_at_success'].split()))
    for q in qs:f.prime(q)
    sf=f.success(n,e,ps)
    name=f'first{e}at{n}'
    f.write(f'theorem {name} : {n}%2 = 1 ∧ 2^{e} < {n} ∧ Squarefree ({n} - 2^{e}) ∧\n    (∀ i : ℕ, i < {e} → ¬ Squarefree ({n} - 2^i)) := by')
    f.write(f'  refine ⟨by decide,by decide,{sf},?_⟩')
    f.write('  intro i hi h\n  have hs := Nat.squarefree_iff_prime_squarefree.mp h\n  have cases : '+' ∨ '.join('i = '+str(k) for k in range(e))+' := by omega')
    f.write('  rcases cases with '+' | '.join(['rfl']*e))
    for q in qs:f.write(f'  · exact hs {q} pr{q} (by decide +kernel)')
    f.write(f'#print axioms {name}')
f.close()
