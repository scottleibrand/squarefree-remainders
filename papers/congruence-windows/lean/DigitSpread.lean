import DigitWalsh

/-! Prefix collisions spread the energy at one period denominator
uniformly over all subsets of its identifying binary coordinates. -/
namespace DigitCost
open Finset
noncomputable section
variable {I A B : Type} [DecidableEq I] {U R D : Finset I}

lemma select (sr : R ⊆ U) (dd : D ⊆ U) :
    coeff U R (walsh D) = if D = R then 1 else 0 := by
  unfold coeff
  rw [orthogonal dd sr]
  by_cases h : D = R
  · simp [h]
  · simp [h,Ne.symm h]

lemma coeff_sum (S : Finset A) (f : A → Finset I → ℝ) :
    coeff U R (fun x => ∑ a ∈ S, f a x) = ∑ a ∈ S, coeff U R (f a) := by
  simp only [coeff, div_eq_mul_inv, sum_mul]
  rw [sum_comm]

lemma coeff_scale (c : ℝ) (f : Finset I → ℝ) :
    coeff U R (fun x => c * f x) = c * coeff U R f := by
  simp only [coeff, mul_assoc, ← mul_sum, mul_div_assoc]

lemma coeff_prefix (sr : R ⊆ U) (dd : D ⊆ U) (x : Finset I) :
    coeff U R (same D x) =
      (if R ⊆ D then (1/(2:ℝ)^D.card) else 0) * walsh R x := by
  rw [show same D x = (fun y => ∑ s ∈ D.powerset,
        1/(2:ℝ)^D.card * walsh s x * walsh s y) by
      ext y
      simp_rw [mul_assoc]
      exact prefix_expansion D x y]
  rw [coeff_sum _ (fun s y => 1/(2:ℝ)^D.card * walsh s x * walsh s y)]
  calc
    _ = ∑ s ∈ D.powerset, if s = R then (1/(2:ℝ)^D.card) * walsh s x else 0 := by
      refine sum_congr rfl fun s h => ?_
      rw [coeff_scale _ (walsh s),select sr ((mem_powerset.mp h).trans dd)]
      split <;> simp
    _ = _ := by
      simp only [sum_ite_eq',mem_powerset]
      split <;> simp

/-- The hypothesis is a two-sample identity. The weights v index
random tables and e indexes the nonnegative masses by conductor. -/
theorem spread (sr : R ⊆ U) (T : Finset A) (v : A → ℝ) (f : A → Finset I → ℝ)
    (Q : Finset B) (e : B → ℝ) (bits : B → Finset I)
    (sub : ∀ b ∈ Q, bits b ⊆ U)
    (cov : ∀ x y, ∑ a ∈ T, v a * f a x * f a y =
      ∑ b ∈ Q, e b * same (bits b) x y) :
    ∑ a ∈ T, v a * (coeff U R (f a))^2 =
      ∑ b ∈ Q, e b * (if R ⊆ bits b then 1/(2:ℝ)^(bits b).card else 0) := by
  have first (x) : ∑ a ∈ T, v a * coeff U R (f a) * f a x =
      ∑ b ∈ Q, e b * (if R ⊆ bits b then 1/(2:ℝ)^(bits b).card else 0) * walsh R x := by
    have h := congrArg (coeff U R) (funext (cov x))
    rw [coeff_sum T (fun a y => v a * f a x * f a y),
      coeff_sum Q (fun b y => e b * same (bits b) x y)] at h
    refine Eq.trans ?_ (h.trans ?_)
    · refine sum_congr rfl fun a _ => ?_
      rw [coeff_scale _ (f a)]
      ring
    · refine sum_congr rfl fun b hb => ?_
      rw [coeff_scale _ (same (bits b) x),coeff_prefix sr (sub b hb)]
      ring
  have h := congrArg (coeff U R) (funext first)
  rw [coeff_sum T (fun a x => v a * coeff U R (f a) * f a x),
    coeff_sum Q (fun b x => e b * (if R ⊆ bits b then 1/(2:ℝ)^(bits b).card else 0) * walsh R x)] at h
  refine Eq.trans ?_ (h.trans ?_)
  · refine sum_congr rfl fun a _ => ?_
    rw [coeff_scale _ (f a)]
    ring
  · refine sum_congr rfl fun b _ => ?_
    rw [coeff_scale _ (walsh R),select sr sr]
    simp

#print axioms spread
end
end DigitCost
