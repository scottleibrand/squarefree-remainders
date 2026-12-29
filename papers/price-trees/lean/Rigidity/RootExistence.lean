import Rigidity.Eta

/-! Existence of the parameter in FGK (1.1).
The normalized logs decrease, and the same logs with a geometric
correction increase.  Their separation tends to zero uniformly. -/
namespace Rigidity
open Filter Real Topology
noncomputable section

private def normalizedLog (n : ℕ) (x : ℝ) : ℝ :=
  log (fgkSeq x (n+1)) / 2^n

private def fgkLogLimit (x : ℝ) : ℝ := ⨅ n, normalizedLog n x

private theorem seq_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    0 < fgkSeq x n := by
  linarith [(fgkSeq_bounds hx n).1]

private theorem half_square {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    fgkSeq x (n+1)^2 / 2 ≤ fgkSeq x (n+2) := by
  have ha := fgkSeq_bounds hx n
  have hl := rpow_le_rpow_of_exponent_le
    (show 1 ≤ fgkSeq x n by linarith [ha.1]) (show 2*x ≤ 1 by linarith [hx.2])
  rw [rpow_one] at hl
  have hp := rpow_nonneg (seq_pos hx (n+1)).le x
  rw [fgkSeq.eq_3]
  nlinarith [ha.1,ha.2.1]

private theorem log_antitone {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) :
    Antitone (fun n => normalizedLog n x) := by
  apply antitone_nat_of_succ_le
  intro n
  have h := log_le_log (seq_pos hx (n+2)) (fgkSeq_bounds hx (n+1)).2.2
  rw [log_pow] at h
  norm_num at h
  unfold normalizedLog
  rw [pow_succ, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem log_corrected_monotone {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) :
    Monotone (fun n => normalizedLog n x - log 2 / 2^n) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := log_le_log (by have := seq_pos hx (n+1); positivity) (half_square hx n)
  rw [log_div (by have := seq_pos hx (n+1); positivity) (by norm_num), log_pow] at h
  norm_num at h
  unfold normalizedLog
  rw [← sub_div, ← sub_div, pow_succ, div_mul_eq_div_div_swap]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private theorem log_bdd {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) :
    BddBelow (Set.range (fun n => normalizedLog n x)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (log_nonneg (by linarith [(fgkSeq_bounds hx (n+1)).1])) (by positivity)

private theorem log_sandwich {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    normalizedLog n x - log 2 / 2^n ≤ fgkLogLimit x ∧
    fgkLogLimit x ≤ normalizedLog n x := by
  refine ⟨le_ciInf ?_, ciInf_le (log_bdd hx) n⟩
  intro m
  have h : 0 ≤ log 2 := log_nonneg (by norm_num)
  rcases le_total n m with hm | hm
  · exact (log_corrected_monotone hx hm).trans (sub_le_self _ (by positivity))
  · exact (sub_le_self _ (by positivity)).trans (log_antitone hx hm)

private theorem log_uniform :
    TendstoUniformlyOn normalizedLog fgkLogLimit atTop (Set.Icc (0 : ℝ) (1/3)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_div_atTop
    (log 2)
  filter_upwards [h.eventually (eventually_lt_nhds hε)] with n hn x hx
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (log_sandwich hx n).2)]
  linarith [(log_sandwich hx n).1]

private theorem positiveBase_continuous {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hp : ∀ x ∈ s, 0 < f x) :
    ContinuousOn (fun x => f x ^ g x) s := by
  refine (((hf.log (fun x hx => (hp x hx).ne')).mul hg).rexp).congr ?_
  intro x hx
  exact rpow_def_of_pos (hp x hx) _

private theorem seq_continuous (n : ℕ) :
    ContinuousOn (fun x => fgkSeq x n) (Set.Icc (0 : ℝ) (1/3)) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [fgkSeq]; exact continuousOn_const
  | one =>
    simp only [fgkSeq]
    exact continuousOn_const.add
      (positiveBase_continuous continuousOn_const continuousOn_id (by intros; norm_num))
  | more n ha hb =>
    simp only [fgkSeq.eq_3]
    exact ((hb.pow 2).add
      (positiveBase_continuous hb continuousOn_id (fun _ hx => seq_pos hx _))).sub
        (positiveBase_continuous ha (continuousOn_const.mul continuousOn_id)
          (fun _ hx => seq_pos hx _))

private theorem limit_continuous :
    ContinuousOn fgkLogLimit (Set.Icc (0 : ℝ) (1/3)) := by
  apply log_uniform.continuousOn
  apply Eventually.frequently
  apply Eventually.of_forall
  intro n
  exact ((seq_continuous (n+1)).log (fun _ hx => (seq_pos hx _).ne')).div_const _

private theorem log_at_zero : fgkLogLimit 0 = log 3 := by
  have h : ∀ n, normalizedLog n 0 = log 3 := by
    intro n
    induction n with
    | zero => norm_num [normalizedLog,fgkSeq]
    | succ n ih =>
      unfold normalizedLog at ih ⊢
      rw [fgkSeq.eq_3]
      simp only [mul_zero,rpow_zero,add_sub_cancel_right,log_pow]
      rw [pow_succ, div_mul_eq_div_div_swap]
      norm_num
      simpa using ih
  unfold fgkLogLimit
  simp only [h, ciInf_const]

private theorem upper_sign : fgkLogLimit (1/3) < 1 / (1 - (1/3)/2) := by
  have hc : (2:ℝ)^(1/3:ℝ) ≤ 1.3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have h := (log_sandwich (show (1/3:ℝ) ∈ Set.Icc (0:ℝ) (1/3) by norm_num) 0).2
  norm_num [normalizedLog,fgkSeq] at h
  have hp : 0 < 2 + (2:ℝ)^(1/3:ℝ) := by positivity
  have hd := log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 3))
  rw [log_div hp.ne' (by norm_num)] at hd
  linarith [log_three_lt_d9]

theorem fgk_root_positive {x : ℝ} (hx : rootEquation x) : 0 < x := by
  rcases hx.1.1.eq_or_lt with rfl | h
  · have h := tendsto_nhds_unique (log_uniform.tendsto_at hx.1) hx.2
    rw [log_at_zero] at h
    norm_num at h
    linarith [log_three_gt_d9]
  exact h

theorem fgk_root_exists : ∃ x : ℝ, rootEquation x := by
  let f : ℝ → ℝ := fun x => fgkLogLimit x - 1 / (1 - x/2)
  have hc : ContinuousOn f (Set.Icc 0 (1/3)) := by
    refine limit_continuous.sub
      (continuousOn_const.div (continuousOn_const.sub (continuousOn_id.div_const 2)) ?_)
    intro x hx
    change 1 - x/2 ≠ (0:ℝ)
    linarith [hx.2]
  have hl : 0 ≤ f 0 := by
    simp only [f, log_at_zero]
    linarith [log_three_gt_d9]
  have hu : f (1/3) ≤ 0 := sub_nonpos.mpr upper_sign.le
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/3) hc
    (show (0:ℝ) ∈ Set.Icc (f (1/3)) (f 0) from ⟨hu,hl⟩)
  refine ⟨x,hx,?_⟩
  have he : fgkLogLimit x = 1 / (1 - x/2) := sub_eq_zero.mp h
  rw [← he]
  exact log_uniform.tendsto_at hx

/- If x is a root then the logarithm at stage n+2 is at least 2^n.
An increase in x by h raises this logarithm by at most 2^n h/3:
the logarithmic loss in each subsequent squaring only increases. -/
private def logLoss (n : ℕ) (x : ℝ) : ℝ :=
  2 * log (fgkSeq x n) - log (fgkSeq x (n+1))

private theorem logLoss_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    0 ≤ logLoss n x := by
  have h := log_le_log (seq_pos hx (n+1)) (fgkSeq_bounds hx n).2.2
  rw [log_pow] at h
  norm_num at h
  exact sub_nonneg.mpr h

private theorem logLoss_step {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1/3)) (n : ℕ) :
    exp (-logLoss (n+1) x) =
      1 - exp ((x-2) * log (fgkSeq x (n+1))) * (exp (x * logLoss n x) - 1) := by
  have ha := seq_pos hx n
  have hb := seq_pos hx (n+1)
  have hc := seq_pos hx (n+2)
  have hd : exp (2 * log (fgkSeq x (n+1))) = fgkSeq x (n+1) ^ 2 := by
    rw [two_mul,exp_add,exp_log hb,sq]
  unfold logLoss
  rw [neg_sub, exp_sub, exp_log hc, hd, sub_mul, exp_sub, hd, mul_sub x, exp_sub]
  rw [fgkSeq.eq_3, rpow_def_of_pos hb, rpow_def_of_pos ha]
  rw [mul_comm (log (fgkSeq x (n+1))) x,
    show log (fgkSeq x n) * (2*x) = x * (2 * log (fgkSeq x n)) by ring]
  field_simp
  ring

private theorem initial_growth {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/3))
    (hy : y ∈ Set.Icc (0:ℝ) (1/3)) (h : x ≤ y) :
    log (fgkSeq y 1) - log (fgkSeq x 1) ≤ (y-x)/3 ∧
    x * logLoss 0 x ≤ y * logLoss 0 y := by
  have hdy := sub_nonneg.mpr h
  have hu : (2:ℝ)^y ≤ 1.3 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    have ht := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show y * (↑(3:ℕ):ℝ) ≤ 1 by norm_num; linarith [hy.2])
    rw [rpow_one] at ht
    exact ht.trans (by norm_num)
  have hp : 0 < (2:ℝ)^x := by positivity
  have hq : 0 < (2:ℝ)^y := by positivity
  have diff : (2:ℝ)^y - 2^x ≤ y-x := by
    have ha := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne', log_rpow (by norm_num), log_rpow (by norm_num)] at ha
    have hb : 1 - (y-x)*0.7 ≤ (2:ℝ)^x / 2^y := by
      nlinarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le hdy]
    rw [le_div_iff₀ hq] at hb
    nlinarith [mul_le_mul_of_nonneg_left hu hdy]
  have hpx : 0 < 2 + (2:ℝ)^x := by positivity
  have hpy : 0 < 2 + (2:ℝ)^y := by positivity
  have hs : log (2 + (2:ℝ)^y) - log (2 + (2:ℝ)^x) ≤ (y-x)/3 := by
    have ha := log_le_sub_one_of_pos (div_pos hpy hpx)
    rw [log_div hpy.ne' hpx.ne'] at ha
    have hb : (2 + (2:ℝ)^y)/(2 + (2:ℝ)^x) ≤ 1 + (y-x)/3 := by
      rw [div_le_iff₀ hpx]
      nlinarith [mul_le_mul_of_nonneg_left (one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hx.1) hdy]
    linarith
  refine ⟨by simpa only [fgkSeq] using hs, ?_⟩
  have hm : 1/6 ≤ logLoss 0 y := by
    have hd := log_le_sub_one_of_pos (div_pos hpy (by norm_num : (0:ℝ) < 3))
    rw [log_div hpy.ne' (by norm_num)] at hd
    simp only [logLoss,fgkSeq]
    linarith [log_two_gt_d9, log_three_lt_d9]
  have he : logLoss 0 x - logLoss 0 y ≤ (y-x)/3 := by
    simp only [logLoss,fgkSeq]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hm hdy, mul_le_mul_of_nonneg_left he hx.1,
    mul_le_mul_of_nonneg_left hx.2 hdy]

private theorem growth_at_root {x y : ℝ} (hx : rootEquation x)
    (hy : rootEquation y) (h : x ≤ y) (n : ℕ) :
    log (fgkSeq y (n+1)) - log (fgkSeq x (n+1)) ≤ (2:ℝ)^n * ((y-x)/3) ∧
    x * logLoss n x ≤ y * logLoss n y := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using initial_growth hx.1 hy.1 h
  | succ n ih =>
    have hmin : (2:ℝ)^n ≤ log (fgkSeq x (n+1)) := by
      have hc := tendsto_nhds_unique (log_uniform.tendsto_at hx.1) hx.2
      have hu := (log_sandwich hx.1 n).2
      rw [hc] at hu
      have hb : 1 ≤ 1 / (1-x/2) := by
        rw [le_div_iff₀ (show (0:ℝ) < 1-x/2 by linarith [hx.1.2])]
        linarith [hx.1.1]
      have hd := hb.trans hu
      unfold normalizedLog at hd
      rw [le_div_iff₀ (by positivity)] at hd
      simpa using hd
    have hle : (x-2) * log (fgkSeq x (n+1)) ≤ (y-2) * log (fgkSeq y (n+1)) := by
      have h1 := mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr h)
      have h2 := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 2-y by linarith [hy.1.2])
      have h3 : 0 ≤ y * (2:ℝ)^n * (y-x) :=
        mul_nonneg (mul_nonneg hy.1.1 (by positivity)) (sub_nonneg.mpr h)
      have h4 := mul_nonneg (show (0:ℝ) ≤ 2^n by positivity) (sub_nonneg.mpr h)
      nlinarith
    have hm : logLoss (n+1) x ≤ logLoss (n+1) y := by
      apply neg_le_neg_iff.mp
      apply exp_le_exp.mp
      rw [logLoss_step hy.1,logLoss_step hx.1]
      apply sub_le_sub_left
      exact mul_le_mul (exp_le_exp.mpr hle) (sub_le_sub (exp_le_exp.mpr ih.2) le_rfl)
        (sub_nonneg.mpr (one_le_exp_iff.mpr
          (mul_nonneg hx.1.1 (logLoss_nonneg hx.1 n)))) (exp_pos _).le
    refine ⟨?_, mul_le_mul h hm (logLoss_nonneg hx.1 _) hy.1.1⟩
    unfold logLoss at hm
    rw [pow_succ]
    linarith [ih.1]

private theorem roots_not_lt {x y : ℝ} (hx : rootEquation x) (hy : rootEquation y) :
    ¬ x < y := by
  intro h
  have hp : 1/(1-y/2) - 1/(1-x/2) ≤ (y-x)/3 := by
    apply le_of_tendsto (hy.2.sub hx.2)
    apply Eventually.of_forall
    intro n
    rw [← sub_div, div_le_iff₀ (by positivity), mul_comm]
    exact (growth_at_root hx hy h.le n).1
  have hx0 : 0 < 1-x/2 := by linarith [hx.1.2]
  have hy0 : 0 < 1-y/2 := by linarith [hy.1.2]
  have hxy : (1-x/2)*(1-y/2) ≤ 1 := by
    nlinarith [hx.1.1,hy.1.1,mul_nonneg hx0.le hy.1.1]
  rw [div_sub_div _ _ hy0.ne' hx0.ne', div_le_iff₀ (mul_pos hy0 hx0)] at hp
  nlinarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr h.le)]

theorem fgk_root_existsUnique : ∃! x : ℝ, rootEquation x := by
  obtain ⟨x,hx⟩ := fgk_root_exists
  refine ⟨x,hx,?_⟩
  intro y hy
  exact le_antisymm (not_lt.mp (roots_not_lt hx hy)) (not_lt.mp (roots_not_lt hy hx))

end
end Rigidity
