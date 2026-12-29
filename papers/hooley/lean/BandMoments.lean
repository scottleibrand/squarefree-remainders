import BandWindow
import FiniteUpper
import FiniteLower

/-! Quantitative quadratic comparison for every admissible radius and cutoff. -/
open DeltaOrder Filter Topology Finset
noncomputable section
namespace DeltaLimit.Width

def P (w : ℝ) (x : ℕ) :=
  (∑ n ∈ Icc 1 x, delta n w ^ 2) / ((x:ℝ)*Real.log x)

def H (R : ℝ) (x : ℕ) := pool x (bandHeight R x)

lemma pool_peak {x : ℕ} (hx : 0 < Real.log x) (w : ℝ) :
    pool x (fun n => (cloud n hx).peak w) = P w x := by
  unfold pool P
  have h : (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * ((cloud n hx).peak w)^2) =
      (Real.log x)^2 * ∑ n ∈ Icc 1 x, delta n w ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [peak_square hx (mem_Icc.mp hn).1,one_mul]
  have ht := (Real.log_pos_iff (Nat.cast_nonneg x)).mp hx
  rw [h]
  field_simp

lemma pool_young {f g h : ℕ → ℝ} {r a b d : ℝ} {x : ℕ} (hx : 0 < Real.log x)
    (hd : 0 < d) (hb : ∀ n, 0 ≤ r * f n ∧ r * f n ≤ a * g n + b * h n) :
    r^2 * pool x f ≤ (1+d)*a^2 * pool x g + ((1+d)/d)*b^2 * pool x h := by
  unfold pool
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  rw [mul_left_comm (r^2),mul_left_comm ((1+d)*a^2),mul_left_comm ((1+d)/d*b^2),
    ← mul_add,← mul_pow]
  refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (hb n).1 (hb n).2 2).trans ?_)
    (weight_nn n)
  field_simp
  nlinarith only [sq_nonneg (d*a*g n-b*h n)]

theorem compare {d w : ℝ} (A : Cut d) (hw : 0 < w) (hd : 0 < d) (h1 : d < 1) :
    ∀ᶠ q in bands,
      w^2 * H q.1 q.2 ≤ (1+d) * P w q.2 + ((1+d)/d)*w^2 * pool q.2 (err A w q.1 q.2) ∧
      P w q.2 ≤ (1+d)*(factor w d)^2 * H q.1 q.2 +
        ((1+d)/d)*(factor w d)^2 * pool q.2 (err A w q.1 q.2) := by
  filter_upwards [admissible A.pos] with q hq
  let x := q.2
  let R := q.1
  have hx : 0 < Real.log x := hq.1
  let F := fun n => (cloud n hx).peak w
  have h := sandwich hx hq.2 hw hd.le h1
  have hp : pool x F = P w x := pool_peak hx w
  constructor
  · have hn (n : ℕ) : 0 ≤ w*bandHeight R x n ∧
        w*bandHeight R x n ≤ 1*F n + w*err A w R x n :=
      ⟨mul_nonneg hw.le (sharp_nn R x n),by rw [one_mul]; exact (h n).1⟩
    simpa only [H,hp,one_pow,mul_one] using pool_young hx hd hn
  · have hn (n : ℕ) : 0 ≤ 1*F n ∧ 1*F n ≤ factor w d * bandHeight R x n +
        factor w d * err A w R x n := by
      rw [one_mul,← mul_add]
      exact ⟨(cloud n hx).peak_nn w,(h n).2⟩
    simpa only [H,hp,one_pow,one_mul] using pool_young hx hd hn

lemma P_bound (pair : RawEstimate) {w : ℝ} (hw : 0 < w) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ x in atTop, P w x ≤ b := by
  obtain ⟨b,hb,h⟩ := finiteUpper pair hw
  refine ⟨b,hb, ?_⟩
  filter_upwards [largeLog.eventually (eventually_gt_atTop 0)] with x hx
  have h1 := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hx
  exact (div_le_iff₀ (by positivity : 0 < (x:ℝ)*Real.log x)).mpr (by simpa only [target,one_mul] using h x hx)

lemma H_bound (pair : RawEstimate) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ q in bands, H q.1 q.2 ≤ b := by
  obtain ⟨b,hb,h⟩ := P_bound pair zero_lt_one
  obtain ⟨A⟩ := Tent.cut (1/2) (by norm_num)
  have t : Tendsto Prod.snd bands atTop := tendsto_snd.mono_left curry_le_prod
  refine ⟨2*b+3,by positivity,?_⟩
  filter_upwards [t.eventually h, compare A zero_lt_one (by norm_num) (by norm_num),
    (err_decay pair A 1).eventually_lt_const zero_lt_one] with q hp hs he
  linarith only [hb,hp,hs.1,he]

lemma factor_ge {d w : ℝ} (hw : 0 < w) (hd : 0 < d) (h1 : d < 1) :
    0 ≤ (1+d)*(factor w d)^2 - w^2 := by
  have h : w ≤ factor w d := by
    rw [factor,le_div_iff₀ (by linarith)]
    nlinarith
  exact sub_nonneg.mpr ((pow_le_pow_left₀ hw.le h 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))

/-- The finite divisor statistic approaches the low-band estimate in the
iterated limit. This step does not require the existence of a band limit. -/
theorem approach (pair : RawEstimate) {w : ℝ} (hw : 0 < w) :
    Tendsto (fun q => P w q.2 - w^2 * H q.1 q.2) bands (𝓝 0) := by
  have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ d < 1 :=
    Eventually.and (show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin)
      (h0.eventually_lt_const zero_lt_one)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨b,_,hb⟩ := P_bound pair hw
    have t : Tendsto Prod.snd bands atTop := tendsto_snd.mono_left curry_le_prod
    have hd0 : Tendsto (fun d : ℝ => -(d*b)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (h0.mul_const b).neg
    obtain ⟨d,⟨hd,h1⟩,h⟩ := (small.and (hd0.eventually_const_lt ha)).exists
    obtain ⟨A⟩ := Tent.cut d hd
    have ht := (err_decay pair A w).const_mul ((1+d)/d*w^2)
    rw [mul_zero] at ht
    filter_upwards [t.eventually hb, compare A hw hd h1,
      ht.eventually_lt_const (sub_pos.mpr h)] with q hq hc he
    linarith only [hc.1,he,mul_le_mul_of_nonneg_left hq hd.le]
  · intro a ha
    obtain ⟨b,_,hb⟩ := H_bound pair
    have hf : Tendsto (fun d => factor w d) (𝓝[>] 0) (𝓝 w) := by
      simpa [factor,Pi.div_def] using
        ((h0.const_mul 2).const_add w).div (h0.const_sub 1) (by norm_num)
    have hd0 : Tendsto (fun d : ℝ => ((1+d)*(factor w d)^2-w^2)*b)
        (𝓝[>] 0) (𝓝 0) := by
      convert (((h0.const_add 1).mul (hf.pow 2)).sub_const (w^2)).mul_const b using 2
      ring
    obtain ⟨d,⟨hd,h1⟩,h⟩ := (small.and (hd0.eventually_lt_const ha)).exists
    obtain ⟨A⟩ := Tent.cut d hd
    have ht := (err_decay pair A w).const_mul ((1+d)/d*(factor w d)^2)
    rw [mul_zero] at ht
    filter_upwards [hb, compare A hw hd h1,
      ht.eventually_lt_const (sub_pos.mpr h)] with q hq hc he
    linarith only [hc.2,he,mul_le_mul_of_nonneg_left hq (factor_ge hw hd h1)]

#print axioms approach

end DeltaLimit.Width
