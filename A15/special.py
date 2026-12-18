"""Strengthen the finite checklist to classify every 14-test failure."""
from sympy import factorint,isprime

def extra(File,good):
    special=[int(r['n']) for r in good if int(r['success_or_zero'])==15]
    f=File('Extra','Basic')
    f.write('def special : List ℕ := '+str(special))
    f.write('''def Classified (n : ℕ) := Certify.Good 14 n ∨ (Certify.Good 15 n ∧ n ∈ special)
theorem clear {n : ℕ} (c : Classified n) : Certify.Good 15 n := by
  rcases c with ⟨i,h,g,d,t⟩|h
  · exact ⟨i,h,by omega,d,t⟩
  · exact h.1
theorem comp {n : ℕ} (d : ℕ) (h : 1 < d ∧ d < n ∧ d ∣ n) : ¬ Nat.Prime n := by
  intro hp
  have v := (Nat.dvd_prime hp).mp h.2.2
  omega
''')
    for n in special:
        qs=[min(int(p) for p,e in factorint(n-2**i).items() if e>1) for i in range(1,15)]
        for q in qs:f.prime(q)
        f.write(f'theorem bad{n} : ¬ Certify.Good 14 {n} := by')
        f.write('  rintro ⟨i,hi,hj,_,hs⟩\n  have hh := Nat.squarefree_iff_prime_squarefree.mp hs')
        f.write('  have h : '+' ∨ '.join(f'i = {i}' for i in range(1,15))+' := by omega')
        f.write('  rcases h with '+' | '.join(['rfl']*14))
        for q in qs:f.write(f'  · exact hh {q} pr{q} (by decide +kernel)')
        if isprime(n):f.prime(n)
        else:
            d=min(factorint(n))
            f.write(f'theorem composite{n} : ¬ Nat.Prime {n} := comp {d} (by decide +kernel)')
        fac=factorint(n-1)
        if max(fac.values())==1:
            term=f.success(n,0,sorted(map(int,fac)))
            f.write(f'theorem zero{n} : Squarefree ({n} - 2^0) := {term}')
        else:
            q=min(int(p) for p,e in fac.items() if e>1)
            f.prime(q)
            f.write(f'theorem nozero{n} : ¬ Squarefree ({n} - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h {q} pr{q} (by decide +kernel)')
    f.write('theorem allBad : Safe (fun n => ¬ Certify.Good 14 n) special := '+
            ''.join(f'cons bad{n} (' for n in special)+'nil'+')'*len(special))
    f.close()
    return special

def consequences(emit,ns):
    primes=[n for n in ns if isprime(n)]
    zeros=[n for n in ns if max(factorint(n-1).values())>1]
    emit('''open Sieve.Extra
theorem fullList (old : Census14) (more : MoreCoverage) (n : ℕ)
    (hn : 1 < n) (ho : n%2=1) (hu : n < upper15) :
    ¬ Certify.Good 14 n ↔ n = N ∨ n ∈ special := by
  constructor
  · intro bad
    by_cases le : n ≤ N
    · exact Or.inl (le.eq_or_lt.resolve_right (fun lt => bad (lower14 old n hn lt ho)))
    have m := more n ⟨hn,ho,bad⟩ (by omega) hu
    exact Or.inr (((classified n m).resolve_left bad).2)
  · rintro (rfl | h)
    · exact endpoint14.1
    · exact allBad n h

def failsZero (n : ℕ) := n ∈ failures 14 ∧ ¬ Squarefree (n - 2^0)
theorem notPrimeN : ¬ Nat.Prime N := comp 42437 (by decide +kernel)
''')
    def split():
        emit('  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h')
        emit('  rcases h with '+' | '.join('rfl' for _ in ns))
    if zeros:
        m=min(zeros)
        emit(f'''theorem minimumZero (old : Census14) (more : MoreCoverage) :
    IsLeast {{n | failsZero n}} {m} := by
  refine ⟨⟨⟨by decide, by decide, bad{m}⟩, nozero{m}⟩, ?_⟩
  intro n hn
  obtain ⟨⟨h1,ho,bad⟩,z⟩ := hn
  by_contra! lt
  have hu : n < upper15 := lt.trans (by decide)
  rcases (fullList old more n h1 ho hu).mp bad with rfl | h
  · exact z at_zero''')
        split()
        for n in ns:emit('  · '+('omega' if n>=m else f'exact z zero{n}'))
        emit('#print axioms minimumZero')
    if primes:
        q=min(primes)
        emit(f'''theorem minimumPrimePositive (old : Census14) (more : MoreCoverage) :
    IsLeast {{n | Nat.Prime n ∧ n ∈ failures 14}} {q} := by
  refine ⟨⟨pr{q}, by decide, by decide, bad{q}⟩, ?_⟩
  intro n hn
  obtain ⟨hp,h1,ho,bad⟩ := hn
  by_contra! lt
  have hu : n < upper15 := lt.trans (by decide)
  rcases (fullList old more n h1 ho hu).mp bad with rfl | h
  · exact notPrimeN hp''')
        split()
        for n in ns:emit('  · '+('omega' if n>=q else f'exact composite{n} hp'))
        emit('#print axioms minimumPrimePositive')
    if not set(primes).intersection(zeros):
        emit('''theorem allPrimes (old : Census14) (more : MoreCoverage)
    (p : ℕ) (hp : Nat.Prime p) (hu : p < upper15) :
    ∃ i : ℕ, i ≤ 14 ∧ 2^i < p ∧ Squarefree (p-2^i) := by
  by_cases two : p = 2
  · subst p
    exact ⟨0,by decide,by decide,by norm_num⟩
  have ho := hp.eq_two_or_odd.resolve_left two
  by_cases good : Certify.Good 14 p
  · obtain ⟨i,_,hl,lt,sq⟩ := good
    exact ⟨i,hl,lt,sq⟩
  rcases (fullList old more p hp.one_lt ho hu).mp good with rfl | h
  · exact (notPrimeN hp).elim''')
        split()
        for n in ns:emit('  · '+(f'exact ⟨0, by decide, by decide, zero{n}⟩' if n in primes else f'exact (composite{n} hp).elim'))
        emit('#print axioms allPrimes')
    emit('#print axioms fullList')
