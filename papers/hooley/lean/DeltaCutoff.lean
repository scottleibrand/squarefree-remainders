import DeltaEuler

/-! At scales a=1/log x and 2a, the difference of the two *positive*
smooth cutoffs dominates the cost of replacing the first by the sharp
indicator p ≤ x. The total cost follows by specializing the zeta
comparison at frequency zero. -/
noncomputable section
open Real Filter Topology Finset
namespace DeltaOrder

def sharp (x : ℕ) (b : ℝ) :=
  ∑ p ∈ (x+1).primesBelow, (p:ℝ)⁻¹ * cos (b*log p)

private lemma cutoff_scalar {r : ℝ} (hr : 0 ≤ r) :
    |(if r ≤ 1 then (1:ℝ) else 0) - exp (-r)| ≤
      4*(exp (-r) - exp (-(2*r))) := by
  rw [show -(2*r) = -r + -r by ring,exp_add]
  have hu := exp_le_one_iff.mpr (neg_nonpos.mpr hr)
  have hv := exp_pos (-r)
  split_ifs with h
  · have hd : (4:ℝ)⁻¹ ≤ exp (-r) := by
      rw [exp_neg]
      exact one_div_le_one_div_of_le (exp_pos r)
        ((exp_le_exp.mpr h).trans (by linarith [exp_one_lt_d9] : exp 1 ≤ 4))
        |> fun q => by simpa only [one_div] using q
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    norm_num at hd
    nlinarith
  · have hd : exp (-r) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) (exp_le_exp.mpr (le_of_not_ge h)))
    rw [zero_sub,abs_neg,abs_of_pos hv]
    nlinarith

private lemma cutoff_prime {x p : ℕ} (hx : 0 < log x) (hp : Nat.Prime p) (b : ℝ) :
    let a := (log x)⁻¹
    |(if p ≤ x then (p:ℝ)⁻¹ * cos (b*log p) else 0) - coeff p a * cos (b*log p)| ≤
      4 * (coeff p a * cos (0*log p) - coeff p (2*a) * cos (0*log p)) := by
  let a := (log x)⁻¹
  let r := a * log p
  have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hx.le)
    (log_nonneg (by exact_mod_cast hp.pos))
  have cmp : r ≤ 1 ↔ p ≤ x := by
    have xp : (0:ℝ) < x := (lt_trans (by norm_num : (0:ℝ)<1) ((log_pos_iff (Nat.cast_nonneg x)).mp hx))
    rw [show r = log p / log x by unfold r a; ring, div_le_iff₀ hx,one_mul,
      log_le_log_iff (by exact_mod_cast hp.pos) xp]
    exact Nat.cast_le
  let v : ℝ := if p ≤ x then 1 else 0
  have e := cutoff_scalar hr
  simp only [cmp] at e
  have id : (if p ≤ x then (p:ℝ)⁻¹ * cos (b*log p) else 0) =
      (p:ℝ)⁻¹*v*cos (b*log p) := by unfold v; split_ifs <;> simp
  dsimp only
  rw [id,← sub_mul]
  unfold coeff
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹),
    zero_mul,cos_zero,mul_one,mul_one, ← mul_sub]
  have h := mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
  rw [show -((log x)⁻¹) * log p = -r by unfold r a; ring,
    show -(2*(log x)⁻¹) * log p = -(2*r) by unfold r a; ring]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans (h.trans_eq ?_)
  ring

lemma sharp_smooth {x n : ℕ} (hx : 0 < log x) (hxn : x < n) (b : ℝ) :
    let a := (log x)⁻¹
    |sharp x b - smoothed n a b| ≤ 4 * (smoothed n a 0 - smoothed n (2*a) 0) := by
  have eq : (x+1).primesBelow = n.primesBelow.filter (fun p => p ≤ x) := by
    ext p
    rw [mem_filter, Nat.mem_primesBelow, Nat.mem_primesBelow]
    exact ⟨fun h => ⟨⟨by omega,h.2⟩,by omega⟩,fun h => ⟨by omega,h.1.2⟩⟩
  dsimp only [sharp,smoothed]
  rw [eq,sum_filter,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp =>
    cutoff_prime hx (Nat.mem_primesBelow.mp hp).2 b)

theorem sharp_uniform (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℕ) (b : ℝ), 0 < log x → |b| ≤ R →
      |sharp x b + log ((log x)⁻¹ + |b|)| ≤ C := by
  obtain ⟨C,hC,h⟩ := smooth_uniform (4+R)
  refine ⟨9*C+4*log 2,by have := log_pos (by norm_num : (1:ℝ)<2); positivity,?_⟩
  intro x b hx hb
  let a := (log x)⁻¹
  have ha : 0 < a := inv_pos.mpr hx
  have ht : a ≤ 2 := by
    have htwo : (2:ℝ) ≤ x := by
      have h' : (1:ℝ) < x := (log_pos_iff (Nat.cast_nonneg x)).mp hx
      have : 1 < x := by exact_mod_cast h'
      exact_mod_cast (show 2 ≤ x from this)
    unfold a
    rw [inv_le_iff_one_le_mul₀ hx]
    linarith [log_le_log (by norm_num) htwo,log_two_gt_d9]
  obtain ⟨n,hn,h₁,h₂,h₃⟩ := ((eventually_gt_atTop x).and
    ((h a b ha (by linarith)).and ((h a 0 ha (by rw [abs_zero]; linarith)).and
      (h (2*a) 0 (by positivity) (by rw [abs_zero]; linarith))))).exists
  have hc := sharp_smooth hx hn b
  rw [abs_zero,add_zero] at h₂ h₃
  rw [log_mul (by norm_num) ha.ne'] at h₃
  change |sharp x b - smoothed n a b| ≤ 4 * (smoothed n a 0 - smoothed n (2*a) 0) at hc
  change |sharp x b + log (a + |b|)| ≤ _
  obtain ⟨h₄,h₅⟩ := abs_le.mp hc
  obtain ⟨h₆,h₇⟩ := abs_le.mp h₁
  have h₈ := (abs_le.mp h₂).2
  have h₉ := (abs_le.mp h₃).1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms sharp_uniform
end DeltaOrder
