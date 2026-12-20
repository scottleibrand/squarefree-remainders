import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] [DecidableEq I] in
lemma sqnorm (T : Finset I) (u : I → ℂ) :
    ‖∑ j ∈ T, u j * conj (u j)‖ = ∑ j ∈ T, ‖u j‖^2 := by
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

omit [DecidableEq I] in
lemma gramExpand (G : Finset I) (A : I → I → ℂ) (w : I → ℂ) :
    ∑ j, (∑ i ∈ G, w i * A i j) * conj (∑ i ∈ G, w i * A i j) =
      ∑ i ∈ G, ∑ k ∈ G, w i * conj (w k) * (∑ j, A i j * conj (A k j)) := by
  simp only [map_sum, map_mul, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

/-- Full-column correlations control any linear combination of the good rows. -/
lemma gram (G : Finset I) (A : I → I → ℂ) (w : I → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ i ∈ G, ∀ k ∈ G, ‖∑ j, A i j * conj (A k j)‖ ≤
      (if i = k then (Fintype.card I : ℝ) else 0) + B) :
    ∑ j, ‖∑ i ∈ G, w i * A i j‖^2 ≤
      (Fintype.card I + (G.card : ℝ) * B) * ∑ i ∈ G, ‖w i‖^2 := by
  rw [← sqnorm, gramExpand]
  calc
    _ ≤ ∑ i ∈ G, ∑ k ∈ G, ((if i = k then (Fintype.card I : ℝ) * ‖w i‖^2 else 0) +
          B * (‖w i‖ * ‖w k‖)) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i hi => (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      refine (mul_le_mul_of_nonneg_left (hc i hi k hk) (by positivity)).trans ?_
      by_cases he : i = k
      · subst k
        simp only [ite_true]
        exact le_of_eq (by ring)
      · simp only [he, ↓reduceIte]
        exact le_of_eq (by ring)
    _ = (Fintype.card I : ℝ) * ∑ i ∈ G, ‖w i‖^2 + B * (∑ i ∈ G, ‖w i‖)^2 := by
      simp only [sum_add_distrib, sq, sum_mul_sum]
      simp only [mul_sum]
      congr 1
      refine sum_congr rfl fun i hi => ?_
      simp [hi]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left
        (sq_sum_le_card_mul_sum_sq (s := G) (f := fun i => ‖w i‖)) hb
      linarith

/-- Duality for the indicator of a subset of columns. -/
lemma energy (G T : Finset I) (A : I → I → ℂ) {B : ℝ} (hb : 0 ≤ B)
    (hc : ∀ i ∈ G, ∀ k ∈ G, ‖∑ j, A i j * conj (A k j)‖ ≤
      (if i = k then (Fintype.card I : ℝ) else 0) + B) :
    ∑ i ∈ G, ‖∑ j ∈ T, A i j‖^2 ≤ (Fintype.card I : ℝ) *
      (Fintype.card I + (G.card : ℝ) * B) := by
  let s i := ∑ j ∈ T, A i j
  let u j := ∑ i ∈ G, conj (s i) * A i j
  let E := ∑ i ∈ G, ‖s i‖^2
  have hsum : E = ‖∑ j ∈ T, u j‖ := by
    unfold u
    rw [sum_comm]
    simp_rw [← mul_sum]
    conv_rhs =>
      arg 1
      arg 2
      ext i
      rw [mul_comm]
    exact (sqnorm G s).symm
  have hg : ∑ j, ‖u j‖^2 ≤ (Fintype.card I + (G.card : ℝ) * B) * E := by
    simpa only [Complex.norm_conj] using gram G A (fun i => conj (s i)) hb hc
  have h : E^2 ≤ (Fintype.card I : ℝ) * ((Fintype.card I + (G.card : ℝ) * B) * E) := by
    calc
      _ ≤ (∑ j ∈ T, ‖u j‖)^2 := by
        rw [hsum]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
      _ ≤ (T.card : ℝ) * ∑ j ∈ T, ‖u j‖^2 := sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact_mod_cast card_le_univ T
        · exact (sum_le_sum_of_subset_of_nonneg (subset_univ T)
            (fun i _ _ => sq_nonneg ‖u i‖)).trans hg
  by_cases hE : 0 < E
  · rw [sq, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h hE
  · exact (le_of_not_gt hE).trans (by positivity)

omit [Fintype I] [DecidableEq I] in
lemma rms (G : Finset I) (s : I → ℝ) {R : ℝ} (hg : 0 < G.card)
    (hr : 0 ≤ R) (hs : ∀ i ∈ G, 0 ≤ s i)
    (he : ∑ i ∈ G, (s i)^2 ≤ R^2 * G.card) : ∏ i ∈ G, s i ≤ R^G.card := by
  have hp : 0 < (G.card : ℝ) := by exact_mod_cast hg
  have h := Real.geom_mean_le_arith_mean G (fun _ => 1) (fun i => (s i)^2)
    (fun _ _ => zero_le_one) (by simpa using hp) (fun i _ => sq_nonneg _)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  have h' := pow_le_pow_left₀ (by positivity) (h.trans ((div_le_iff₀ hp).2 he)) G.card
  rw [Real.rpow_inv_natCast_pow (by positivity) hg.ne', prod_pow, pow_right_comm R] at h'
  exact (sq_le_sq₀ (prod_nonneg hs) (by positivity)).1 h'

/-- One term in Ryser's expansion, allowing exceptional rows. -/
lemma columnProduct (G T : Finset I) (A : I → I → ℂ) {B R : ℝ}
    (hg : 0 < G.card) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (ha : ∀ i j, ‖A i j‖ ≤ 1)
    (hc : ∀ i ∈ G, ∀ k ∈ G, ‖∑ j, A i j * conj (A k j)‖ ≤
      (if i = k then (Fintype.card I : ℝ) else 0) + B)
    (he : (Fintype.card I : ℝ) * (Fintype.card I + (G.card : ℝ) * B) ≤ R^2 * G.card) :
    ‖∏ i, ∑ j ∈ T, A i j‖ ≤ R^G.card * (Fintype.card I : ℝ)^Gᶜ.card := by
  rw [norm_prod, ← prod_mul_prod_compl G]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact rms G (fun i => ‖∑ j ∈ T, A i j‖) hg hr (fun _ _ => norm_nonneg _)
      ((energy G T A hb hc).trans he)
  · calc
      _ ≤ ∏ _i ∈ Gᶜ, (Fintype.card I : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro i _
        apply (norm_sum_le _ _).trans
        apply (sum_le_sum (fun j _ => ha i j)).trans
        simpa using (Nat.cast_le (α := ℝ)).2 (card_le_univ T)
      _ = _ := prod_const _

end
end RunSpacing
