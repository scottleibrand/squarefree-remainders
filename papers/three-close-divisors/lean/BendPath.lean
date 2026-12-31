import BendRootShift
import BendLogShift
namespace TripleBend
open Real Filter AiryODE TripleCount
noncomputable section

/-- A single walk law on its intrinsic length scale. -/
def PathLaw (v c : ℝ) :=
  ∃ D : ℝ, 0 < D ∧ ∀ (K : ℕ) (A s : ℝ), 1 ≤ A → 0 ≤ s → s ≤ 1/4 →
    (K:ℝ)*s^2 ≤ 1 →
    walk (rates v K) s (bendIndex v K) 0 A ≤
      D*(1+A)^3 * exp (s*A - c*root3 K - 5/6*log (K+1:ℝ))

lemma entrancePrice {D ε : ℝ} (hp : 0 < D) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ M : ℕ,
      D*(1+startHeight T M)^3 ≤ exp (ε*(log T+M)) := by
  have k := (Small.const D).mul (((Small.const 8).add Small.linear).pow 3)
  filter_upwards [k.pay he,eventually_ge_atTop (1:ℝ)] with T u t
  intro M
  rw [mul_add ε]
  apply le_trans _ (u M)
  have p := startPos t M
  apply mul_le_mul_of_nonneg_left _ hp.le
  apply pow_le_pow_left₀ (by linarith : 0 ≤ 1+startHeight T M)
  unfold startHeight slackWidth
  linarith [log_nonneg t]

theorem ratesToWalk {v c : ℝ} (h : RootRate v) (hc : 0 ≤ c) (p : PathLaw v c) :
    walkGoal v (c*root3 (centre v)) := by
  obtain ⟨D,hp,w⟩ := p
  intro ε he
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  have d := positiveDrift h
  have q : 0 < drift v/4 := by positivity
  have z := positiveCentre h
  filter_upwards [ready h,entrancePrice hp ha,slackSmall ha,shiftRoot q z hc,shiftLog q z ha,
    eventually_ge_atTop (1:ℝ)] with T fit pay slack' part1 part2 t
  intro K M kt
  have j : 1 ≤ startHeight T M := by
    rw [startHeight];linarith [widthPos t,Nat.cast_nonneg (α:=ℝ) M]
  have o := (mul_le_mul_of_nonneg_right kt (sq_nonneg (radial T))).trans_eq
    (radialSquare (zero_lt_one.trans_le t))
  apply (w K _ _ j fit.nn fit.small o).trans
  refine (mul_le_mul_of_nonneg_right (pay M) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp,walkBill,distance]
  have l : radial T * startHeight T M ≤ a*(log T+M) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ fit.nn) (slack' M)
    have s : 0 < CapHistory.slack := by
      unfold CapHistory.slack CapHistory.toll;linarith [log_pos (by norm_num : (1:ℝ)<45),TripleEntropy.cpos]
    linarith [Nat.cast_nonneg (α:=ℝ) M,log_pos (by norm_num : (1:ℝ)<3)]
  have a1 := part1 K (Nat.cast_nonneg _)
  have a2 := part2 K (Nat.cast_nonneg _)
  unfold a at *
  linarith only [a1,a2,l,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) M)]

theorem clockLaw {v c : ℝ} (h : RootRate v) (hc : 0 ≤ c) (p : PathLaw v c) :
    CapHistory.TimeGoal (leadingCost v) (c*root3 (centre v)) (powerTerm v) :=
  clocksFromWalk h (ratesToWalk h hc p)

end
end TripleBend
#print axioms TripleBend.clockLaw
