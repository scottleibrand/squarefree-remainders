import LogMean

/-! A reference mean at every positive log degree, including its Λ-convolution. -/
open Filter Topology Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

variable {f g : AF} {a b C : ℝ} {k d : ℕ}

lemma sum_add (f g : AF) (x : ℝ) : summ (f+g) x = summ f x + summ g x := by
  simp only [summ,ArithmeticFunction.add_apply,sum_add_distrib]

lemma sum_scale (c : ℝ) (f : AF) (x : ℝ) : summ (c • f) x = c * summ f x := by
  simp only [summ,smul_map,smul_eq_mul,Finset.mul_sum]

theorem Mean.add (hf : Mean f d a) (hg : Mean g d b) : Mean (f+g) d (a+b) := by
  unfold Mean
  simp only [sum_add,add_div]
  exact Tendsto.add hf hg

theorem Mean.diff (hs : Mean (f+g) d a) (hg : Mean g d b) : Mean f d (a-b) := by
  unfold Mean at hs ⊢
  simp only [sum_add,add_div] at hs
  simpa only [add_sub_cancel_right] using hs.sub (show Tendsto _ _ _ from hg)

theorem Mean.scale (hf : Mean f d a) (c : ℝ) : Mean (c • f) d (c*a) := by
  unfold Mean
  simp only [sum_scale,mul_div_assoc]
  exact Tendsto.const_mul c hf

theorem good_mean (h : Good f k a C) (hC : 0 ≤ C) : Mean f (k+1) a := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul (C*2^k)
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with x hx hl
  have hx0 := zero_lt_one.trans hx
  have hl0 := zero_lt_one.trans_le hl
  rw [Real.norm_eq_abs,div_sub' (by positivity), abs_div,
    abs_of_pos (by positivity : 0 < x*(Real.log x)^(k+1))]
  rw [show x * Real.log x ^ (k+1) * a = a*x*Real.log x ^ (k+1) by ring]
  apply (div_le_div_of_nonneg_right (h x hx.le) (by positivity)).trans
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+Real.log x)
    (show 1+Real.log x ≤ 2*Real.log x by linarith) k
  rw [mul_pow] at he
  rw [Pi.inv_apply,pow_succ]
  field_simp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left he hC

lemma nn_z : NN Z := by
  intro n
  by_cases h : n = 0
  · simp [h]
  rw [zon h]
  exact zero_le_one

private theorem reference_aux (k : ℕ) :
    ∃ (r : AF) (b C : ℝ), NN r ∧ 0 < b ∧ 0 ≤ C ∧ Good r k b C ∧
      D r = ((↑(k+1) + 1 : ℝ) • (Λ * r)) := by
  induction k with
  | zero =>
    refine ⟨Z*Z,1,2,nn_z.mul nn_z,by norm_num,by norm_num,two,?_⟩
    rw [D_mul, D_Z, mul_assoc, mul_left_comm Z Λ Z]
    simp only [Nat.zero_add,Nat.cast_one,add_smul,one_smul]
  | succ k ih =>
    obtain ⟨r,b,C,hr,hb,hC,h,e⟩ := ih
    refine ⟨Z*r,_,_,nn_z.mul hr,by positivity,by positivity,h.next hb.le hC,?_⟩
    rw [D_mul,D_Z,e,mul_assoc,mul_smul_comm,mul_left_comm Z Λ r]
    push_cast
    simp only [add_smul,one_smul]
    ac_rfl

theorem reference (hd : 1 ≤ d) :
    ∃ (r : AF) (b : ℝ), NN r ∧ 0 < b ∧ Mean r d b ∧ Mean (Λ*r) (d+1) (b/(d+1)) := by
  obtain _ | k := d
  · omega
  obtain ⟨r,b,C,hr,hb,hC,h,e⟩ := reference_aux k
  have H := good_mean h hC
  refine ⟨r,b,hr,hb,H,?_⟩
  have t := H.der hr
  rw [e] at t
  have hc : (↑(k+1) + 1 : ℝ) ≠ 0 := by positivity
  simpa only [inv_smul_smul₀ hc, inv_mul_eq_div] using t.scale (↑(k+1) + 1 : ℝ)⁻¹

#print axioms Mean.diff
#print axioms reference

end PrimeLogs
