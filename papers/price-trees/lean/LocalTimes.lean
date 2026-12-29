import FullCost

/-! Two separate tests for the duration of a branch. The lower bound
may use its own comparison prices for each branch and schedule. -/
namespace Ties
open Finset MeasureTheory Filter
noncomputable section
variable {p : Word → ℝ} {A c : Word → ℝ} {Q : Priority p} {V S : Finset Word}

def income (Q : Priority p) (r : Word) (S : Finset Word) (q : Word → ℝ) :=
  ∑ i ∈ cut r S, q i * score Q S i

lemma income_absent (Q : Priority p) (h : Ancestral S) (r : Word)
    (e : r ∉ S) (q : Word → ℝ) : income Q r S q = 0 := by
  have f := not_nonempty_iff_eq_empty.mp (fun a => e (mem_cut.mp ((rooted_cut h r).here a)).1)
  rw [income,f,sum_empty]

lemma Paid.local_test (a : Times V A) (h : Paid V Q A c) (r : Word) (q : Word → ℝ) :
    Earns (fun t => income Q r (active V A t) q) (∑ i ∈ cut r V, q i*c i) := by
  apply (h.test (cut r V) q).congr
  filter_upwards with t
  symm
  have sub : cut r (active V A t) ⊆ cut r V := fun _ g =>
    mem_cut.mpr ⟨active_sub _ _ _ (mem_cut.mp g).1,(mem_cut.mp g).2⟩
  apply sum_subset sub
  intro i iv e
  have no : i ∉ active V A t := fun h => e (mem_cut.mpr ⟨h,(mem_cut.mp iv).2⟩)
  rw [score_absent Q (a.tree t) no,mul_zero]

theorem Paid.upper (a : Times V A) (h : Paid V Q A c) (r : Word) (b : ℝ)
    (lower : ∀ t, r ∈ active V A t → b ≤ income Q r (active V A t) p) :
    A r*b ≤ ∑ i ∈ cut r V, p i*c i := by
  apply (earns_pulse (a.nn r) b).le_ae (h.local_test a r p)
  filter_upwards [ae_other 0,ae_other (A r)] with t hn hm
  by_cases k : t ∈ Set.Icc 0 (A r)
  · rw [pulse,Set.indicator_of_mem k]
    exact lower t ((a.until r t (lt_of_le_of_ne k.1 hn.symm)).mpr (lt_of_le_of_ne k.2 hm))
  · have no : r ∉ active V A t := fun e =>
      k ⟨(active_mem.mp e).2.1.le,(active_mem.mp e).2.2.le⟩
    rw [pulse,Set.indicator_of_notMem k,income_absent Q (a.tree t) r no]

theorem Paid.lower (a : Times V A) (h : Paid V Q A c) (r : Word) (q : Word → ℝ)
    (upper : ∀ t, r ∈ active V A t → income Q r (active V A t) q ≤ 1) :
    ∑ i ∈ cut r V, q i*c i ≤ A r := by
  apply le_trans _ (mul_one (A r)).le
  apply (h.local_test a r q).le (earns_pulse (a.nn r) _)
  intro t
  by_cases e : r ∈ active V A t
  · have k : t ∈ Set.Icc 0 (A r) := ⟨(active_mem.mp e).2.1.le,(active_mem.mp e).2.2.le⟩
    rw [pulse,Set.indicator_of_mem k]
    exact upper _ e
  rw [income_absent Q (a.tree t) r e]
  exact pulse_nonneg _ _ zero_le_one _

/-- A uniform constant for the signs, absolute values, and lower
income of every active branch. -/
structure SlopeBounds (p : Word → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  signs : ∀ Q : Priority p, Signs Q
  bound : ∀ (Q : Priority p) S, Ancestral S → ∀ x ∈ S, |score Q S x| ≤ 1
  income_bound : ∀ (Q : Priority p) S, Ancestral S → ∀ r ∈ S, δ * p r ≤ income Q r S p

/-- Comparison prices only for a single branch along a chain of
tests. No common assignment at distinct roots or priorities is needed. -/
def CompareAt (T : Scale p) (b : ℝ) (V : Finset Word) (c : Word → ℝ) :=
  ∀ (Q : Priority p) (A : Word → ℝ), Times V A → ∀ r ∈ V,
    ∃ q, (∀ t, r ∈ active V A t → income Q r (active V A t) q ≤ 1) ∧
      b * T.tick r ≤ ∑ i ∈ cut r V, q i*c i

#print axioms Paid.upper
#print axioms Paid.lower
end
end Ties
