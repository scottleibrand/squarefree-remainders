import TripleMeshArea
namespace TripleCount
open Real TripleEntropy Set
noncomputable section
variable {v : ℝ}

lemma logSpacing : log 3 ≤ 3*log (3/2) ∧ log (3/2) ≤ log 3 := by
  have q := log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ (3/2)^3 by norm_num)
  rw [log_pow] at q
  norm_num at q
  exact ⟨q,log_le_log (by norm_num) (by norm_num)⟩

theorem centreRange (hv : v ∈ Ioo (1/log 3) 1) (eq : equation v = 0) :
    1/3 ≤ drift v ∧ 0 < centre v ∧ centre v ≤ 3/10 := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  have a := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume)
    (show 0 ≤ TripleEntropy.join v by linarith) intervalIntegrable_const
    (bendCont.intervalIntegrable _ _) (fun x hx => belowBend hv eq hx.2)
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at a
  have z : TripleEntropy.join v ≤ v * areaToJoin v := by
    rw [mul_comm v,←div_le_iff₀ vp,div_eq_mul_one_div];exact a
  have m : 1/3 ≤ log (3/2)/log 3 := (le_div_iff₀ g).mpr (by linarith [logSpacing.1])
  have low : 1/3 ≤ drift v := by unfold drift; linarith
  have pd : 0 < drift v := by linarith
  have t : 9/10 ≤ 1/log 3 := (le_div_iff₀ g).mpr (by linarith [log_three_lt_d9])
  exact ⟨low,div_pos (sub_pos.mpr hv.1) pd,(div_le_iff₀ pd).mpr (by linarith [hv.2])⟩

def countLine (t : ℝ) (K : ℕ) := (t+log (3/2)*K)/log 3
def countAt (t : ℝ) (K : ℕ) := ⌊countLine t K⌋₊

lemma countRound {t : ℝ} (ht : 0 ≤ t) (K : ℕ) :
    (countAt t K : ℝ) ≤ countLine t K ∧ countLine t K < countAt t K+1 := by
  have g := gp0
  have p : 0 < log (3/2) := by linarith [logSpacing.1]
  exact ⟨Nat.floor_le (by unfold countLine;positivity),Nat.lt_floor_add_one _⟩

theorem countDistinct {t : ℝ} (ht : 0 ≤ t) {K J : ℕ} (h : K+3 ≤ J) :
    countAt t K < countAt t J := by
  have g := gp0
  have p : 0 < log (3/2) := by linarith [logSpacing.1]
  have e : countLine t K + 1 ≤ countLine t J := by
    unfold countLine
    rw [← div_self g.ne',←add_div, div_le_div_iff_of_pos_right g]
    have hh : (K:ℝ) + 3 ≤ J := by exact_mod_cast h
    linarith [logSpacing.1,mul_le_mul_of_nonneg_left hh p.le]
  have : (countAt t K : ℝ) < countAt t J := by
    linarith [(countRound ht K).1,(countRound ht J).2]
  exact_mod_cast this
end
end TripleCount
#print axioms TripleCount.centreRange
#print axioms TripleCount.countDistinct
