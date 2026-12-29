import LogReference

/-! Transfer an asymptotic to convolution by Λ using a positive reference. -/
open Filter Topology Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

variable {f r : AF} {a b : ℝ} {d : ℕ}

lemma initial_bound (f : AF) {x y : ℝ} (h : x ≤ y) :
    |summ f x| ≤ ∑ n ∈ Icc 1 ⌊y⌋₊, |f n| := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc (le_refl _) (Nat.floor_mono h)) fun _ _ _ => abs_nonneg _

theorem compare_sums (hf : Mean f d a) (hr : Mean r d b) (hn : NN r) (hb : 0 < b)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      |summ f x - (a/b)*summ r x| ≤ ε*summ r x + C := by
  unfold Mean at hf hr
  have left := (hf.sub (hr.const_mul (a/b))).abs
  rw [div_mul_cancel₀ a hb.ne',sub_self,abs_zero] at left
  have t := left.eventually_lt (hr.const_mul ε) (mul_pos he hb)
  obtain ⟨y,h⟩ := eventually_atTop.mp ((eventually_gt_atTop (1:ℝ)).and t)
  let A := ∑ n ∈ Icc 1 ⌊y⌋₊, |f n|
  let B := ∑ n ∈ Icc 1 ⌊y⌋₊, |r n|
  have hA : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨A + |a/b| * B, by positivity, fun x => ?_⟩
  rcases le_total y x with hxy|hxy
  · obtain ⟨hx,e⟩ := h x hxy
    have hx0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    have hz : 0 < x * Real.log x ^ d := by positivity
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hz, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hz] at e
    exact e.le.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (mul_nonneg he.le (hn.summ _))
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (initial_bound f hxy)
    (mul_le_mul_of_nonneg_left (initial_bound r hxy) (abs_nonneg _))

lemma mangoldt_bound {x : ℝ} (hx : 1 ≤ x) : summ Λ x ≤ x*Real.log x := by
  have hx0 := zero_le_one.trans hx
  calc
    _ ≤ ∑ _n ∈ Icc 1 ⌊x⌋₊, Real.log x := by
      refine sum_le_sum fun n hn => vonMangoldt_le_log.trans ?_
      exact Real.log_le_log (zero_lt_one.trans_le (div_mem hx hn).1)
        ((Nat.le_floor_iff hx0).mp (mem_Icc.mp hn).2)
    _ = (⌊x⌋₊:ℝ)*Real.log x := by simp [Nat.card_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) (Real.log_nonneg hx)

lemma compare_convolution {c ε C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : ℝ, |summ f x - c*summ r x| ≤ ε*summ r x + C) {x : ℝ} (hx : 1 ≤ x) :
    |summ (Λ*f) x - c*summ (Λ*r) x| ≤ ε*summ (Λ*r) x + C*(x*Real.log x) := by
  have hx0 := zero_le_one.trans hx
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mangoldt_bound hx) hC))
  rw [summ_mul _ _ hx0,summ_mul _ _ hx0]
  unfold summ
  rw [Finset.mul_sum, ← sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun n _ => ?_
  change |Λ n * summ f (x/n) - c * (Λ n * summ r (x/n))| ≤
    ε * (Λ n * summ r (x/n)) + C * Λ n
  rw [mul_left_comm c, ← mul_sub, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
      mul_left_comm ε, mul_comm C, ← mul_add]
  exact mul_le_mul_of_nonneg_left (h _) vonMangoldt_nonneg

lemma small_errors {u v w : ℝ → ℝ} {b : ℝ}
    (hv : Tendsto v atTop (𝓝 b)) (hw : Tendsto w atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ᶠ x in atTop, |u x| ≤ ε * v x + C * w x) : Tendsto u atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ =>
    ha.trans_le (abs_nonneg _)),fun a ha => ?_⟩
  have t := (tendsto_id (α := ℝ) (x := atTop)).const_div_atTop b
  obtain ⟨z,hz,e⟩ := ((eventually_gt_atTop (0:ℝ)).and (t.eventually_lt_const ha)).exists
  obtain ⟨C,hC⟩ := h z⁻¹ (by positivity)
  have lim := (hv.const_mul z⁻¹).add (hw.const_mul C)
  rw [mul_zero,add_zero,inv_mul_eq_div] at lim
  filter_upwards [hC,lim.eventually_lt_const e] with x hx hx'
  exact hx.trans_lt hx'

theorem Mean.mangoldt (hf : Mean f d a) (hd : 1 ≤ d) :
    Mean (Λ*f) (d+1) (a/(d+1)) := by
  obtain ⟨r,b,hn,hb,hr,t⟩ := reference hd
  unfold Mean at t ⊢
  have e : Tendsto (fun x : ℝ => summ (Λ*f) x / (x*Real.log x^(d+1)) -
        (a/b)*(summ (Λ*r) x / (x*Real.log x^(d+1)))) atTop (𝓝 0) := by
    have w := Real.tendsto_log_atTop.inv_tendsto_atTop.pow d
    rw [zero_pow (by omega : d ≠ 0)] at w
    refine small_errors t w (fun ε he => ?_)
    obtain ⟨C,hC,h⟩ := compare_sums hf hr hn hb he
    refine ⟨C,?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have hx0 := zero_lt_one.trans hx
    have hl := Real.log_pos hx
    have hz : 0 < x * Real.log x ^ (d+1) := by positivity
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hz]
    apply (div_le_div_of_nonneg_right (compare_convolution hC h hx.le) hz.le).trans
    rw [add_div, mul_div_assoc,Pi.inv_apply,inv_pow]
    apply add_le_add le_rfl
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  have m := e.add (t.const_mul (a/b))
  rw [zero_add, ← mul_div_assoc,div_mul_cancel₀ a hb.ne'] at m
  simpa only [sub_add_cancel] using m

#print axioms compare_convolution
#print axioms Mean.mangoldt

end PrimeLogs
