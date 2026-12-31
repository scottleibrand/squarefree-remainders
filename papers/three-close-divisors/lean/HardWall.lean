import HardGrowth
/-! Both time comparisons can use different walls. The first wall is a
bounded distance from the exact count and controls the visit moments.
The second, smooth one is only used once all marks have been removed. -/
namespace TripleBend.Exact
open CapHistory Real TripleCount Tangent
noncomputable section
variable {v s η : ℝ} {K i : ℕ}

def gap : ℝ := 8 * log 5
lemma gapNN : 0 ≤ gap := mul_nonneg (by norm_num) (log_nonneg (by norm_num))

lemma increase (h : i ≤ 2*K) (d : ℕ) :
    log (count i (K+d)) ≤ log (count i K) + d*log 5 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have u := log_le_log (countPos ..) (countFive i (K+d) (by omega))
    rw [log_mul (by norm_num) (countPos ..).ne'] at u
    rw [← Nat.add_assoc,Nat.cast_succ]
    linarith

def speeds (v : ℝ) (K i : ℕ) := 1 / max v⁻¹ (jump (K+8) i)

lemma inc (h : RootRate v) (K) : Monotone (speeds v K) := by
  intro i j hij
  exact one_div_le_one_div_of_le (lt_of_lt_of_le (inv_pos.mpr h.pos) (le_max_left _ _))
    (max_le_max le_rfl (jumpMono _ hij))

lemma cap (h : RootRate v) (K i) : speeds v K i ≤ v := by
  refine (one_div_le_one_div_of_le (inv_pos.mpr h.pos) (le_max_left _ _)).trans_eq ?_
  rw [one_div,inv_inv]

lemma base (f : Fit v s η) (K : ℕ) : 2*η ≤ speeds v K 0 := by
  have d : v⁻¹ ≤ 2 := by
    rw [←one_div,div_le_iff₀ f.vp];linarith [f.bottom]
  have t : jump (K+8) 0 ≤ 2 := by
    rw [jump,countZero,log_one,sub_zero]
    exact (logCountLe 1 _).trans (by norm_num;linarith only [log_three_lt_d9])
  exact (by linarith only [f.weak,f.v1] : 2*η ≤ 1/2).trans
    (one_div_le_one_div_of_le (lt_of_lt_of_le (inv_pos.mpr f.vp) (le_max_left _ _)) (max_le d t))

lemma levelExact (h : RootRate v) (a : ℝ) (hi : i ≤ bendIndex v K) :
    level (speeds v K) a i = log (count i (K+8)) - a := by
  induction i with
  | zero => simp [countZero]
  | succ i ih =>
    rw [stepLevel,ih (by omega),speeds,one_div_one_div,max_eq_right (jumpLow h hi),jump]
    ring

def boundary (v : ℝ) (K M : ℕ) := wall (speeds v K) (M+1+gap)

lemma barrier (h : RootRate v) (f : Fit v s η) (K M : ℕ) :
    Barrier v η (boundary v K M) :=
  gridBarrier (inc h K) f.pos f.v1 (base f K) (cap h K) _

theorem compare (h : RootRate v) (M : ℕ) (hi : i < bendIndex v K) :
    boundary v K M i ≤ log (count (i+1) K) - M - 1 ∧
    log (count (i+1) K) - M - 1 ≤ boundary v K M i + gap := by
  have u := (horizonSpan h.slope.lo h.slope.hi K).2
  change horizon (TripleEntropy.join v) _ ≤ _ at u
  rw [cutExact] at u
  rw [boundary,wall,levelExact h _ hi]
  have a := increase (show i+1 ≤ 2*K from hi.trans_le u) 8
  norm_num at a
  have b := log_le_log (countPos ..) (countMono (i+1) (show K ≤ K+8 by omega))
  unfold gap
  constructor <;> linarith

lemma first (h : RootRate v) (K M : ℕ) :
    max 0 (0-boundary v K M 0) ≤ (M:ℝ)+1+gap := by
  have p : 0 < speeds v K 0 := one_div_pos.mpr
    (lt_of_lt_of_le (inv_pos.mpr h.pos) (le_max_left _ _))
  rw [boundary,wall,stepLevel,zeroLevel]
  exact max_le (by have := gapNN;positivity) (by linarith only [one_div_pos.mpr p])
end
end TripleBend.Exact
#print axioms TripleBend.Exact.barrier
#print axioms TripleBend.Exact.compare
