import Finish

namespace Sieve.Finish

def failures (k : ℕ) : Set ℕ :=
  {n | 1 < n ∧ n % 2 = 1 ∧ ¬ Certify.Good k n}

def primeFailures (k : ℕ) : Set ℕ :=
  {n | Nat.Prime n ∧ n % 36 = 7 ∧ ¬ PrimeCert.Good k n}

theorem minimum14 (c : Census14) : IsLeast (failures 14) N := by
  refine ⟨⟨by decide, by decide, endpoint14.1⟩, ?_⟩
  intro n h
  exact le_of_not_gt (fun lt => h.2.2 (lower14 c n h.1 lt h.2.1))

theorem minimumClass (c : Census7) : IsLeast (primeFailures 11) P := by
  obtain ⟨hp, hr, bad, _⟩ := endpoint7
  refine ⟨⟨hp, hr, bad⟩, ?_⟩
  intro n h
  exact le_of_not_gt (fun lt => h.2.2 (lower7 c n lt h.2.1))

theorem throughN (c : Census14) {n : ℕ} (hn : 1 < n)
    (ho : n % 2 = 1) (h : n ≤ N) : Certify.Good 15 n := by
  rcases h.eq_or_lt with rfl | lt
  · exact endpoint14.2
  obtain ⟨i,hi,hi',hs,hf⟩ := lower14 c n hn lt ho
  exact ⟨i, hi, by omega, hs, hf⟩

theorem throughP (c : Census7) {n : ℕ} (hr : n % 36 = 7)
    (h : n ≤ P) : PrimeCert.Good 12 n := by
  rcases h.eq_or_lt with rfl | lt
  · exact endpoint7.2.2.2
  intro hp
  obtain ⟨i,hi,hs,hf⟩ := lower7 c n lt hr hp
  exact ⟨i, by omega, hs, hf⟩

theorem nextWitness : T ∈ failures 15 := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨i,hi,hl,_,hs⟩
  exact Rare.odd16Bad i (by omega) (by omega) hs

theorem nextBounds (c : Census14) :
    ∃ m : ℕ, IsLeast (failures 15) m ∧ N < m ∧ m ≤ T := by
  classical
  have ex : ∃ m : ℕ, m ∈ failures 15 := ⟨T, nextWitness⟩
  have h := Nat.find_spec ex
  exact ⟨Nat.find ex, ⟨h, fun _ ha => Nat.find_min' ex ha⟩,
    lt_of_not_ge (fun le => h.2.2 (throughN c h.1 h.2.1 le)), Nat.find_min' ex nextWitness⟩

end Sieve.Finish
#print axioms Sieve.Finish.minimum14
#print axioms Sieve.Finish.minimumClass
#print axioms Sieve.Finish.throughN
#print axioms Sieve.Finish.throughP
#print axioms Sieve.Finish.nextWitness
#print axioms Sieve.Finish.nextBounds
