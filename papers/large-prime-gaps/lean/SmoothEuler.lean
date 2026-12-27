import SmoothBridge

namespace Protected.Moment
open Finset Real
noncomputable section

def ratio (s : ℝ) (p : ℕ) := exp ((s-1)*log p)

lemma ratio_pos (s p) : 0 < ratio s p := exp_pos _

lemma ratio_small {s : ℝ} {p : ℕ} (h : s ≤ 1/2) (hp : p.Prime) :
    ratio s p ≤ 3/4 := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p := by linarith
  have est : ratio s p ^ 2 ≤ (p:ℝ)⁻¹ := by
    rw [ratio,sq,←exp_add]
    nth_rw 3 [←exp_log pp]
    rw [←exp_neg,exp_le_exp]
    nlinarith [log_natCast_nonneg p]
  have half := inv_anti₀ (by norm_num : (0:ℝ)<2) p2
  nlinarith

lemma partial_ratio {s : ℝ} {p : ℕ} (h : s ≤ 1/2) (hp : p.Prime) (n : ℕ) :
    ∑ a ∈ range n, ratio s p ^ a ≤ exp (4 * ratio s p) := by
  have nn := (ratio_pos s p).le
  have sm := ratio_small h hp
  cases n with
  | zero => simp [(exp_pos _).le]
  | succ n =>
    rw [sum_range_succ',pow_zero]
    refine le_trans ?_ (Real.add_one_le_exp _)
    apply add_le_add_left
    refine (series nn (by linarith : ratio s p < 1) n).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1-ratio s p)]
    nlinarith

lemma euler {s : ℝ} {y : ℕ} (sp : 0 ≤ s) (h : s ≤ 1/2) (hy : 2 ≤ y) (n : ℕ) :
    (∏ p ∈ past y, ∑ a ∈ range n, ratio s p ^ a) ≤
    exp (4 * exp (s*log y) * (4 + 8*log (2*log y))) := by
  have u := recip y hy (past y) (fun p hp => ⟨(in_past.mp hp).2,(in_past.mp hp).1.le⟩)
  have m := prod_le_prod₀ (s := past y) (fun p _ => sum_nonneg (s := range n)
    (fun a _ => pow_nonneg (ratio_pos s p).le a))
    (fun p hp => partial_ratio h (in_past.mp hp).2 n)
  refine m.trans ?_
  rw [←Real.exp_sum,exp_le_exp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 4*exp (s*log y)))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  have pp : (0:ℝ) < p := Nat.cast_pos.mpr (in_past.mp hp).2.pos
  rw [ratio,sub_mul,one_mul,exp_sub,mul_assoc,one_div,←div_eq_mul_inv,exp_log pp]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (log_le_log pp (Nat.cast_le.mpr (in_past.mp hp).1.le)) sp)) pp.le) (by norm_num)

/-- Unique factorization turns an arbitrary finite subset into a subgrid. -/
theorem smooth_sum {s : ℝ} {y : ℕ} {F : Finset ℕ} (sp : 0 ≤ s) (h : s ≤ 1/2) (hy : 2 ≤ y)
    (sm : ∀ d ∈ F, 0 < d ∧ d.primeFactors ⊆ past y) :
    (∑ d ∈ F, ratio s d) ≤ exp (4 * exp (s*log y) * (4 + 8*log (2*log y))) := by
  obtain ⟨n,hn⟩ := F.exists_nat_subset_range
  have g := tensor (past y) F (range n) (fun d p => d.factorization p)
    (fun p i => ratio s p ^ i) (fun _ _ _ _ => pow_nonneg (ratio_pos ..).le _)
    (fun d hd p _ => mem_range.mpr ((Nat.factorization_lt p (sm d hd).1.ne').trans
      (mem_range.mp (hn hd))))
  have eq (d) (hd : d ∈ F) :
      ratio s d = ∏ p ∈ past y, (ratio s p)^(d.factorization p) := by
    have u := log_sum d (sm d hd).1.ne'
    rw [ratio,←u,mul_sum,Real.exp_sum]
    rw [←prod_subset (sm d hd).2 (fun p _ hp => by
      rw [d.factorization.notMem_support_iff.mp hp,pow_zero])]
    refine prod_congr rfl fun p _ => ?_
    rw [ratio,←exp_nat_mul,mul_left_comm]
  rw [sum_congr rfl eq]
  refine le_trans (g ?_) (euler sp h hy n)
  intro d hd e he agree
  apply Nat.factorization_inj (sm d hd).1.ne' (sm e he).1.ne'
  ext p
  by_cases hp : p ∈ past y
  · exact agree p hp
  exact (d.factorization.notMem_support_iff.mp (mt (@(sm d hd).2 p) hp)).trans
    (e.factorization.notMem_support_iff.mp (mt (@(sm e he).2 p) hp)).symm

#print axioms smooth_sum
end
end Protected.Moment
