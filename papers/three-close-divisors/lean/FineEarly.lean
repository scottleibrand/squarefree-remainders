import FineWindow
namespace TripleCount.Fine
open Real Filter TripleEntropy Finset
noncomputable section
variable {v : ℝ}

lemma cardinal {N : ℕ} {E S : ℝ} (he : 16 ≤ E) (sc : 1/4*√(T N) ≤ S)
    (pt : 0 < T N) (pl : 0 < L N) :
    0 < S ∧ ∀ n : ℕ, (n:ℝ) ≤ 2*T N → 2*√(n:ℝ) ≤ S*exp (E/L N*L N) := by
  refine ⟨lt_of_lt_of_le (by positivity) sc,?_⟩
  intro n hn
  rw [div_mul_cancel₀ E pl.ne']
  have k : 2*√2 ≤ 1/4*exp E := by
    linarith only [show √(2:ℝ) ≤ 2 by rw [sqrt_le_iff];norm_num, he, add_one_le_exp E]
  calc
    _ ≤ 2*√(2*T N) := by gcongr
    _ = 2*√2*√(T N) := by rw [sqrt_mul (by norm_num : (0:ℝ)≤2),mul_assoc]
    _ ≤ 1/4*exp E*√(T N) := mul_le_mul_of_nonneg_right k (sqrt_nonneg _)
    _ ≤ _ := by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right sc (exp_pos _).le

def base (v : ℝ) (N : ℕ) := price (leadingCost v) (airyCost v) (polynomial v) N

/-- Count the disjoint windows before converting their mass to arithmetic
volume. The starting time is explicitly credited in this formula. -/
theorem early (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∃ C : ℝ, Early (fun N => base v N - 2*leadingCost v*start N + C) (fun _ => 0) := by
  obtain ⟨E,he,h⟩ := windows hv eq
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have hc : 0 ≤ width v + 2 := by unfold width;linarith [(centreRange hv eq).1]
  refine ⟨3*E,v,2,width v+2,1/10,log 3,heightScale,hv,by norm_num,hc,
    by norm_num,heightLimit,?_⟩
  intro _ _
  filter_upwards [h,durationBounds,heightLimit.eventually (eventually_gt_atTop 0),
    lLimit.eventually (eventually_gt_atTop 0),tLimit.eventually (eventually_gt_atTop 0)]
    with N ok d ph pl pt
  let U := counts v (duration N)
  have sc : 1/4*√(T N) ≤ U.card := countsEnough d.1 d.2.1
  obtain ⟨ps,wide⟩ := cardinal he sc pt pl
  refine ⟨U,fun _ => exp (-price (rate v N) (airyCost v) (polynomial v) N -
    3*(E/L N)*L N) / U.card,?_,?_⟩
  · intro n hn
    have nT : (n:ℝ) ≤ 2*T N := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,z,_⟩ := ok n hn
      exact z
    exact oneCount vp (by norm_num) ph (ok n hn) ps (wide _ nT)
  · rw [sum_const,nsmul_eq_mul,mul_div_cancel₀ _ ps.ne',exp_le_exp]
    unfold base price rate
    rw [div_mul_cancel₀ _ pt.ne',mul_assoc 3,div_mul_cancel₀ E pl.ne',duration]
    exact le_of_eq (by ring)
end
end TripleCount.Fine
#print axioms TripleCount.Fine.early
