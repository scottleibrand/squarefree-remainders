import PriceVariation

/-! A change at one site influences one outside coefficient in proportion
to its size. Summing gives a uniform entropy error independent of the
shape, size and tie order in the remainder of the tree. -/

namespace Ties
open Real Filter Set
open scoped Topology
noncomputable section

theorem slope_le {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0)
    (hg : HasDerivAt g b 0) (eq : f 0 = g 0)
    (e : ∀ᶠ h in 𝓝[>] (0:ℝ), f h ≤ g h) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hf.tendsto_slope_zero_right hg.tendsto_slope_zero_right
  filter_upwards [e,self_mem_nhdsWithin] with h eh hp
  dsimp
  rw [zero_add,eq]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right eh _)
    (inv_nonneg.mpr (le_of_lt (show 0 < h from hp)))

lemma exp_curve (D a : ℝ) :
    HasDerivAt (fun h => exp (D*h)*a) (D*a) 0 := by
  have e := (((hasDerivAt_id' (0:ℝ)).const_mul D).exp).mul_const a
  simpa using e

theorem slope_abs {f : ℝ → ℝ} {x D : ℝ} (hf : HasDerivAt f x 0)
    (e : ∀ᶠ h in 𝓝[>] (0:ℝ), exp ((-D)*h)*f 0 ≤ f h ∧ f h ≤ exp (D*h)*f 0) :
    |x| ≤ D*f 0 := by
  have u := slope_le hf (exp_curve D (f 0)) (by simp) (e.mono fun _ a => a.2)
  have l := slope_le (exp_curve (-D) (f 0)) hf (by simp) (e.mono fun _ a => a.1)
  rw [abs_le]
  exact ⟨by linarith,u⟩

/-- The derivative can be supplied just at h = 0. There is no
differentiation under an integral sign. -/
theorem residual_slope (l : ℝ → List Update) {a b p x : ℝ}
    (hab : a ≤ b) (hp : 0 < p)
    (valid : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ Icc a b, Raise p h (l 0) (l h) z)
    (hd : HasDerivAt (fun h => drop (l h) a b) x 0) :
    |x| ≤ (log 5/p) * drop (l 0) a b := by
  apply slope_abs hd
  filter_upwards [valid,self_mem_nhdsWithin] with h ev hpos
  have hm (z) (hz : z ∈ Icc a b) := abs_le.mp ((ev z hz).bound hp
    (show 0 ≤ h from le_of_lt (show 0 < h from hpos)))
  constructor
  · have e := drop_compare (us := l h) (vs := l 0) (D := (log 5/p)*h) hab
      (fun z hz => (hm z hz).2)
    have w := mul_le_mul_of_nonneg_left e (exp_pos (-((log 5/p)*h))).le
    rw [← mul_assoc, ← exp_add, neg_add_cancel,exp_zero,one_mul] at w
    rw [neg_mul]
    exact w
  · exact drop_compare hab (fun z hz => by linarith [(hm z hz).1])

/-- The local isolated computation retains its actual arrival bonus.
All remaining slope contributions come from strict ancestors. -/
theorem local_error {I : Type} (s : Finset I) (price d change : I → ℝ)
    {p root inside outside : ℝ} (hp : 0 < p)
    (eq : inside - outside = ∑ i ∈ s, change i)
    (slopes : ∀ i ∈ s, |change i| ≤ (log 5/p)*d i)
    (bounds : ∀ i ∈ s, d i ≤ price i)
    (geom : ∑ i ∈ s, price i ≤ (2/3)*root) :
    |outside-inside| ≤ 2 * log 5 / 3 * (root/p) := by
  have hb := div_nonneg (log_nonneg (by norm_num : (1:ℝ)≤5)) hp.le
  rw [abs_sub_comm,eq]
  calc
    _ ≤ ∑ i ∈ s, |change i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (log 5/p)*price i := Finset.sum_le_sum (fun i hi =>
      (slopes i hi).trans (mul_le_mul_of_nonneg_left (bounds i hi) hb))
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left geom hb).trans_eq (by ring)

#print axioms residual_slope
#print axioms local_error
end
end Ties
