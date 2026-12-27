import DefectLabels

namespace Defect
open Finset Real Filter
open scoped Classical
noncomputable section
variable {B R n m p : ℕ} {J U S P : Finset ℕ} {Z Y σ ε : ℝ}

def eligible (P S : Finset ℕ) (n : ℕ) :=
  P.filter fun p => active S n p

lemma stop (rp : 0 < R) (zp : 1 ≤ Z) (pr : ∀ p ∈ U, p.Prime ∧ (p:ℝ) ≤ Z)
    (enough : R ≤ (prodP U)^2) :
    ∃ V ⊆ U, R ≤ (prodP V)^2 ∧ (prodP V:ℝ) ≤ Z * √R := by
  let A := U.powerset.filter fun s => R ≤ (prodP s)^2
  have non : A.Nonempty := ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,enough⟩⟩
  obtain ⟨V,hV,small⟩ := exists_min_image A Finset.card non
  obtain ⟨s,b⟩ := mem_filter.mp hV
  have sub := mem_powerset.mp s
  refine ⟨V,sub,b,?_⟩
  rcases V.eq_empty_or_nonempty with e|⟨p,hp⟩
  · rw [e,prodP,prod_empty,Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le zp (one_le_sqrt.mpr (by exact_mod_cast rp))
  have g : (prodP (V.erase p))^2 < R := by
    by_contra! r
    have h := small (V.erase p) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset ..).trans sub),r⟩)
    exact (card_erase_lt_of_mem hp).not_ge h
  have v : (prodP (V.erase p):ℝ) ≤ √R := le_sqrt_of_sq_le (by exact_mod_cast g.le)
  have eq : p * prodP (V.erase p) = prodP V := mul_prod_erase V id hp
  rw [←eq,Nat.cast_mul]
  exact mul_le_mul (pr p (sub hp)).2 v (Nat.cast_nonneg _) (zero_le_one.trans zp)

def winners (P S : Finset ℕ) (B R : ℕ) :=
  (Ioc B (B+R)).filter fun n => R ≤ (prodP (eligible P S n))^2

lemma tally (rp : 0 < R) (zp : 1 ≤ Z) (pr : ∀ p ∈ P, p.Prime ∧ (p:ℝ) ≤ Z) (S : Finset ℕ) (B : ℕ) :
    (winners P S B R).card ≤
      ∑ U ∈ P.powerset.filter (fun U => R ≤ (prodP U)^2 ∧ (prodP U:ℝ) ≤ Z*√R),
        S.card^U.card := by
  let A := P.powerset.filter (fun U => R ≤ (prodP U)^2 ∧ (prodP U:ℝ) ≤ Z*√R)
  let f (U : Finset ℕ) := (Ioc B (B+R)).filter fun n => ∀ p ∈ U, active S n p
  have sub : winners P S B R ⊆ A.biUnion f := by
    intro n hn
    obtain ⟨g,r⟩ := mem_filter.mp hn
    have e : eligible P S n ⊆ P := filter_subset ..
    obtain ⟨U,s,t⟩ := stop rp zp (fun p hp => pr _ (e hp)) r
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨mem_powerset.mpr (s.trans e),t⟩,
      mem_filter.mpr ⟨g,fun _ hp => (mem_filter.mp (s hp)).2⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  refine sum_le_sum ?_
  intro U hu
  obtain ⟨a,c,d⟩ := mem_filter.mp hu
  exact labels (filter_subset ..) (fun p hp => (pr p (mem_powerset.mp a hp)).1)
    c fun n hn => (mem_filter.mp hn).2

#print axioms tally
end
end Defect
