import BoxAlter

namespace Protected
open Finset
open scoped Classical
noncomputable section

/-- First disagreement at the bit numbered i, starting with bit 0. -/
def splitAtBit (x y i : ℕ) :=
  x ≡ y [MOD 2^i] ∧ ¬ x ≡ y [MOD 2^(i+1)]

lemma split_step (x i : ℕ) : splitAtBit x (x + 2^i) i := by
  unfold splitAtBit
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right x (2^i)),Nat.modEq_iff_dvd' (Nat.le_add_right x (2^i)),
    Nat.add_sub_cancel_left]
  exact ⟨dvd_refl _,fun h => (by have := Nat.le_of_dvd (by positivity) h
                                 rw [pow_succ] at this
                                 have : 0 < 2^i := by positivity
                                 omega)⟩

lemma split_unique {x y i j : ℕ} (h : splitAtBit x y i) (g : splitAtBit x y j) : i = j := by
  rcases lt_trichotomy i j with a|a|a
  · exact (h.2 (mod_down a g.1)).elim
  · exact a
  exact (g.2 (mod_down a h.1)).elim

lemma split_transport {x y z i : ℕ} (h : splitAtBit x y i)
    (g : y ≡ z [MOD 2^(i+1)]) : splitAtBit x z i :=
  ⟨h.1.trans (mod_down (Nat.le_succ i) g), fun e => h.2 (e.trans g.symm)⟩

lemma split_chain {x y z i : ℕ} (h : splitAtBit x y i)
    (g : splitAtBit y z (i+1)) : splitAtBit x z i := split_transport h g.1

def groupAt (F : Finset ℕ) (a : ℕ → ℕ) (x i : ℕ) :=
  F.filter (fun d => i < d.factorization 2 ∧ splitAtBit x (a d) i)

def rest (F : Finset ℕ) (a : ℕ → ℕ) (x K : ℕ) :=
  F \ (range K).biUnion (groupAt F a x)

lemma group_disjoint (F : Finset ℕ) (a : ℕ → ℕ) (x : ℕ) {i j : ℕ} (ne : i ≠ j) :
    Disjoint (groupAt F a x i) (groupAt F a x j) := by
  apply disjoint_left.mpr
  intro d hi hj
  exact ne (split_unique (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2)

lemma in_rest {F : Finset ℕ} {a : ℕ → ℕ} {x K d : ℕ}
    (hd : d ∈ F) (v : x ≡ a d [MOD 2^d.factorization 2]) :
    d ∈ rest F a x K := by
  apply mem_sdiff.mpr
  refine ⟨hd,fun z => ?_⟩
  obtain ⟨j,_,g⟩ := mem_biUnion.mp z
  exact (mem_filter.mp g).2.2.2 (mod_down (mem_filter.mp g).2.1 v)

lemma branch_hit {F : Finset ℕ} {a : ℕ → ℕ} {x K i z n : ℕ} {M : Finset Mark}
    (h : common F a K) (pos : ∀ d ∈ F, 0 < d) (size : ∀ d ∈ F, d < n)
    (e : Explain (rest F a x K) id a x M) (sx : Miss F id a x)
    (hi : i < K) (g : splitAtBit x z i)
    (odd : ∀ p ∈ past n, p ≠ 2 → clean (marks M p) p n z) :
    ∃ d ∈ groupAt F a x i, z ≡ a d [MOD d] := by
  have ex : ¬ Miss F id a z := fun mz => g.2 (mod_down hi (h x z sx mz))
  unfold Miss at ex
  push Not at ex
  obtain ⟨d,hd,hit⟩ := ex
  have bd : z ≡ a d [MOD 2^d.factorization 2] := hit.of_dvd (component 2 (pos d hd).ne')
  by_cases u : i < d.factorization 2
  · exact ⟨d,mem_filter.mpr ⟨hd,u,split_transport g (mod_down u bd)⟩,hit⟩
  have t := (mod_down (le_of_not_gt u) g.1).trans bd
  obtain ⟨m,hm,r,b,c⟩ := e.2 d (in_rest hd t)
  change m.1 ∈ d.primeFactors at r
  change m.2.1 < d.factorization m.1 at b
  have bound := b.trans ((Nat.factorization_lt _ (pos d hd).ne').trans (size d hd))
  by_cases eq : m.1 = 2
  · have m2 : x ≡ a d [MOD m.1^d.factorization m.1] := by rw [eq]; exact t
    exact ((e.1 m hm).2 ((digit_eq b m2).trans c)).elim
  apply (odd _ (sub_past (size d hd) r) eq _ bound).elim
  rw [digit_eq b (hit.of_dvd (component _ (pos d hd).ne')),c]
  exact mem_image.mpr ⟨m,mem_filter.mpr ⟨mem_filter.mpr ⟨hm,rfl⟩,rfl⟩,rfl⟩

#print axioms branch_hit
end
end Protected
