import FineTent
namespace TripleCount.Tent
open Real TripleEntropy Filter
noncomputable section
variable {v : ℝ}

/-- This choice keeps both the tilt error and the spectral constants bounded. -/
def aperture (N : ℕ) := 1 / L N

theorem largeHeight (pc : 0 < centre v) :
    ∀ᶠ N : ℕ in atTop, 48 * (L N)^2 ≤ centre v * heightScale N := by
  have s := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/6)).tendsto_div_nhds_zero.comp tLimit).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at s
  filter_upwards [s.eventually (ge_mem_nhds (show (0:ℝ) < centre v /48 by positivity)),
    tLimit.eventually (eventually_gt_atTop 0)] with N u p
  change (log (T N) / (T N)^((1:ℝ)/6))^2 ≤ centre v /48 at u
  rw [div_pow,← rpow_mul_natCast p.le,show 1/(6:ℝ) * ↑(2:ℕ) = 1/3 by norm_num] at u
  have k := (div_le_iff₀ (rpow_pos_of_pos p _)).mp u
  unfold L heightScale
  linarith only [k]

theorem apertureBounds (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∀ᶠ N : ℕ in atTop, 0 < aperture N ∧ aperture N ≤ 1 ∧
      aperture N/4 ≤ 1/10 ∧ 6*aperture N ≤ log 3 - 1/v ∧
      6/(aperture N ^2/8*centre v) ≤ heightScale N ∧
      ∀ K, near v (duration N) K → 8 ≤ aperture N * K := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pc := (centreRange hv eq).2.1
  have gap : 0 < log 3 - 1/v := sub_pos.mpr ((div_lt_iff₀ vp).mpr
    (by linarith [(div_lt_iff₀ g).mp hv.1]))
  filter_upwards [lLimit.eventually (eventually_ge_atTop 3),
    lLimit.eventually (eventually_ge_atTop (6/(log 3-1/v))),
    heightLimit.eventually (eventually_ge_atTop 1),
    largeHeight pc,durationBounds] with N l y h b d
  have pl : 0 < L N := by linarith
  have u := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) l
  have pt : 0 < T N := by linarith only [d.1,d.2.2]
  have gt : heightScale N ≤ T N := by
    rw [← cube pt.le]
    exact le_self_pow₀ h (by decide)
  unfold aperture
  refine ⟨by positivity,by linarith,by linarith,?_,?_,?_⟩
  · rw [←mul_div_assoc,mul_one,div_le_iff₀ pl]
    linarith only [(div_le_iff₀ gap).mp y]
  · rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith only [b]
  · intro K hk
    rw [one_div,inv_mul_eq_div,le_div_iff₀ pl]
    linarith only [b,mul_le_mul_of_nonneg_left gt pc.le,
      mul_le_mul_of_nonneg_left d.2.1 pc.le,hk.1,
      mul_le_mul_of_nonneg_right l pl.le,pl]

lemma wallBudget {M : ℝ} (pm : 0 < M) (R : ℝ) :
    ∀ᶠ N : ℕ in atTop, wallFactor (aperture N/4) R * (2*M) ≤ (L N)^2/2 := by
  filter_upwards [lLimit.eventually (eventually_ge_atTop 1),
    lLimit.eventually (eventually_ge_atTop ((1+32*exp 2)*exp R*(4*M)))] with N l y
  have p : 0 < L N := by linarith
  have e : 8*exp 2/(aperture N/4)=32*exp 2*L N := by unfold aperture;field_simp;ring
  rw [wallFactor,e]
  linarith only [mul_le_mul_of_nonneg_right y p.le,
    mul_le_mul_of_nonneg_right l (mul_pos (exp_pos R) pm).le]
end
end TripleCount.Tent
#print axioms TripleCount.Tent.apertureBounds
#print axioms TripleCount.Tent.wallBudget
