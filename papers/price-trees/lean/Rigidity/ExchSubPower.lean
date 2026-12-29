import Rigidity.PressCosts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Price increases act on a collision deficit by x ↦ 1 − (1 − x)^q.
For 0 < q ≤ 1 this map preserves the required ordering of nested ratios. -/
namespace Rigidity
open Real
noncomputable section

def exchPow (q x : ℝ) := 1 - (1-x)^q

variable {q u v x y c : ℝ}

@[simp] theorem exchPow_zero (q : ℝ) : exchPow q 0 = 0 := by simp [exchPow]

theorem exchPow_mono (hq : 0 < q) (h : u ≤ v) (hv : v < 1) :
    exchPow q u ≤ exchPow q v :=
  sub_le_sub_left (rpow_le_rpow (by linarith : 0 ≤ 1-v) (by linarith : 1-v ≤ 1-u) hq.le) _

private theorem power_slope (hq : 0 < q) (hc : c ≤ 1)
    (hu : 0 ≤ u) (hv : v < 1) (huv : u < v) :
    ∃ t ∈ Set.Ioo u v, exchPow q (c*v) - exchPow q (c*u) =
      (exchPow q v - exchPow q u) * (c * ((1-c*t)/(1-t))^(q-1)) := by
  have aux (a : ℝ) (ha : a ≤ 1) (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt (fun z => exchPow q (a*z)) (a*q*(1-a*t)^(q-1)) t := by
    have h : 0 < 1-a*t := by nlinarith [hu.trans ht.1, ht.2.trans_lt hv]
    have d := ((((hasDerivAt_id' t).const_mul a).const_sub 1).rpow_const
      (p := q) (Or.inl h.ne')).const_sub 1
    simpa [exchPow] using d
  have base (t : ℝ) (ht : t ∈ Set.Icc u v) :
      HasDerivAt (fun z => exchPow q z) (q*(1-t)^(q-1)) t := by
    simpa using aux 1 le_rfl t ht
  obtain ⟨t,ht,H⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun z => exchPow q (c*z)) (fun z => c*q*(1-c*z)^(q-1)) huv
    (fun t ht => (aux c hc t ht).continuousAt.continuousWithinAt)
    (fun t ht => aux c hc t (Set.Ioo_subset_Icc_self ht))
    (fun z => exchPow q z) (fun z => q*(1-z)^(q-1))
    (fun t ht => (base t ht).continuousAt.continuousWithinAt)
    (fun t ht => base t (Set.Ioo_subset_Icc_self ht))
  refine ⟨t,ht,?_⟩
  have h : 0 < 1-t := by linarith [ht.2]
  have h' : 0 < 1-c*t := by nlinarith [hu.trans_lt ht.1]
  rw [div_rpow h'.le h.le]
  apply mul_right_cancel₀ (show q*(1-t)^(q-1) ≠ 0 by positivity)
  rw [← H]
  field_simp

private theorem power_ratio (hq : 0 < q) (hq' : q ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hu : 0 < u) (hv : v < 1) (huv : u ≤ v) :
    exchPow q (c*v) * exchPow q u ≤ exchPow q (c*u) * exchPow q v := by
  rcases huv.eq_or_lt with h|h
  · simp [h]
  obtain ⟨a,ha,ea⟩ := power_slope hq hc' le_rfl (h.trans hv) hu
  obtain ⟨b,hb,eb⟩ := power_slope hq hc' hu.le hv h
  simp only [mul_zero, exchPow_zero, sub_zero] at ea
  have ha' : 0 < 1-a := by linarith [ha.2]
  have hb' : 0 < 1-b := by linarith [hb.2]
  have p : 0 < 1-c*a := by nlinarith [ha.1]
  have cmp : (1-c*a)/(1-a) ≤ (1-c*b)/(1-b) := by
    rw [div_le_div_iff₀ ha' hb']
    nlinarith [ha.2.trans hb.1]
  have r := mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (div_pos p ha') cmp (sub_nonpos.mpr hq')) hc
  have pos : 0 ≤ exchPow q u := (exchPow_zero q).symm.le.trans (exchPow_mono hq hu.le (h.trans hv))
  have dh := sub_nonneg.mpr (exchPow_mono hq h.le hv)
  rw [show exchPow q (c*v) = _ from sub_eq_iff_eq_add.mp eb, ea]
  linear_combination (exchPow q u * (exchPow q v - exchPow q u)) * r

theorem exchPow_ratio (hq : 0 < q) (hq' : q ≤ 1)
    (hx : 0 ≤ x) (hxu : x ≤ u) (hy : 0 ≤ y) (hyv : y ≤ v)
    (huv : u ≤ v) (hv : v < 1) (h : y*u ≤ x*v) :
    exchPow q y * exchPow q u ≤ exchPow q x * exchPow q v := by
  rcases (hx.trans hxu).eq_or_lt with h0|hu
  · rw [← h0, show x = 0 by linarith]
    simp
  have hc : x/u ≤ 1 := (div_le_one hu).mpr hxu
  have y' : y ≤ x/u*v := by rw [div_mul_eq_mul_div, le_div_iff₀ hu]; exact h
  have hpos : 0 ≤ exchPow q u :=
    (exchPow_zero q).symm.le.trans (exchPow_mono hq hu.le (huv.trans_lt hv))
  have lim : x/u*v < 1 := by nlinarith
  apply (mul_le_mul_of_nonneg_right (exchPow_mono hq y' lim) hpos).trans
  simpa only [div_mul_cancel₀ _ hu.ne'] using power_ratio hq hq' (div_nonneg hx hu.le) hc hu hv huv

end
end Rigidity
