import StefWindow
namespace StefPrime
open Real Finset StefCount
noncomputable section

def Apart (d : ℝ) (S : Finset ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ U ⊆ S, ∀ V ⊆ S, U ≠ V → d ≤ |(∑ i ∈ U, f i) - ∑ i ∈ V, f i|

/-- Total rounding error is bounded on every separated configuration.
An inverse-square weight pays for the next interval of length d. -/
lemma telescope {a d : ℝ} (hd : 0 < d) (ha : d ≤ a) :
    1/a^2 + 2/(d*(a+d)) ≤ 2/(d*a) := by
  have h := hd.trans_le ha
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left ha hd.le]

lemma sumEps {d : ℝ} (hd : 0 < d) (S : Finset ℕ)
    (gap : Apart d S (fun i => log i)) (pr : ∀ p ∈ S, 0 < p)
    (y : ℝ) (h : d ≤ y) (lo : ∀ p ∈ S, y ≤ log p) :
    ∑ p ∈ S, eps p ≤ 2/(d*y) := by
  induction S using Finset.induction_on_min generalizing y with
  | empty => rw [sum_empty];exact div_nonneg (by norm_num) (mul_nonneg hd.le (hd.trans_le h).le)
  | insert a S small ih =>
    have new : a ∉ S := fun e => lt_irrefl _ (small _ e)
    have ua := mem_insert_self a S
    have ya := lo a ua
    have da := h.trans ya
    have ap : (0:ℝ) < a := by exact_mod_cast pr a ua
    have step : ∀ p ∈ S, log a+d ≤ log p := by
      intro p hp
      have e := small p hp
      have j := gap {p} (singleton_subset_iff.mpr (mem_insert_of_mem hp)) {a}
        (singleton_subset_iff.mpr ua) (by simp [e.ne'])
      rw [sum_singleton,sum_singleton,abs_of_nonneg (sub_nonneg.mpr
        (log_le_log ap (by exact_mod_cast e.le)))] at j
      linarith
    have prev := ih (fun _ h1 _ h2 => gap _ (h1.trans (subset_insert _ _)) _
      (h2.trans (subset_insert _ _))) (fun _ hi => pr _ (mem_insert_of_mem hi))
      (log a+d) (by linarith) step
    rw [sum_insert new]
    exact ((add_le_add le_rfl prev).trans (telescope hd da)).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hd (hd.trans_le h))
        (mul_le_mul_of_nonneg_left ya hd.le))

lemma robust {d : ℝ} {S : Finset ℕ} (gap : Apart d S fun i => log i)
    (pr : ∀ p ∈ S, Valid p) (small : ∑ p ∈ S, eps p ≤ d/16)
    (f : ℕ → ℝ) (hf : ∀ p ∈ S, f p ∈ Set.Ioc (left p) (right p)) :
    Apart (d/2) S f := by
  have bound (U : Finset ℕ) (hu : U ⊆ S) : |(∑ i ∈ U, log i) - ∑ i ∈ U, f i| ≤ d/4 := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (fun p hp => (pr p (hu hp)).error _ (hf p (hu hp)))).trans
    rw [← mul_sum]
    have b := sum_le_sum_of_subset_of_nonneg hu
      (fun p _ _ => show 0 ≤ eps p by unfold eps; positivity)
    linarith
  intro U hu V hv ne
  have a := abs_le.mp (bound U hu)
  have b := abs_le.mp (bound V hv)
  rcases le_abs.mp (gap U hu V hv ne) with e|e
  · exact le_abs.mpr (Or.inl (by linarith))
  exact le_abs.mpr (Or.inr (by linarith))

lemma box_pos {p : ℕ} (hp : Valid p) : 0 < box p := by
  exact div_pos (sub_pos.mpr hp.lt) (by linarith [hp.lo,hp.lt])

lemma weightBox {S : Finset ℕ} {d : ℝ} (pr : ∀ p ∈ S, Valid p)
    (small : ∑ p ∈ S, eps p ≤ d/16) :
    (∏ p ∈ S, intensity p) ≤ exp (d/2) * ∏ p ∈ S, box p := by
  calc
    _ ≤ ∏ p ∈ S, exp (8*eps p)*box p := prod_le_prod₀
      (fun i hi => show 0 ≤ intensity i from one_div_nonneg.mpr (sub_nonneg.mpr (by
        have l := (pr i hi).large
        by_contra! h
        have z : i = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ (show i < 1 by exact_mod_cast h))
        norm_num [z] at l))) (fun _ h => (pr _ h).pay)
    _ ≤ _ := by
      rw [prod_mul_distrib,← exp_sum,← mul_sum]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith))
        (prod_nonneg fun _ hp => (box_pos (pr _ hp)).le)
end
end StefPrime
#print axioms StefPrime.sumEps
#print axioms StefPrime.robust
#print axioms StefPrime.weightBox
