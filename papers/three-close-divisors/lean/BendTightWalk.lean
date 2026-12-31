import BendConstant
namespace TripleBend
open TripleCount CapHistory Real Filter AiryODE
noncomputable section

variable {v : ℝ}

def entry (D T : ℝ) (M : ℕ) := D * (1+startHeight T M)^2
def walkLog (v D T : ℝ) (K M : ℕ) :=
  walkBill v (airyCost v) (reserve T) T K M + log (2/centre v) + log (entry D T M)

lemma entryPos {D T : ℝ} (p : 0 < D) (t : 1 ≤ T) (M : ℕ) : 0 < entry D T M := by
  have j := startPos t M
  unfold entry;positivity

theorem tightWalk (h : RootRate v) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ K M : ℕ, (K:ℝ) ≤ T →
      walk (rates v K) (radial T) (bendIndex v K) 0 (startHeight T M) ≤
        exp (walkLog v D T K M) := by
  obtain ⟨D,hp,w⟩ := quadratic h
  refine ⟨D,hp,?_⟩
  have d := positiveDrift h
  have q : 0 < drift v/4 := by positivity
  have u := shiftRoot q (positiveCentre h) (intrinsicNN h)
  filter_upwards [ready h,tightSlack,u,fixedLog h,eventually_ge_atTop (1:ℝ)]
    with T fit sh part1 part2 t
  intro K M kt
  have j : 1 ≤ startHeight T M := by
    rw [startHeight];linarith [widthPos t,Nat.cast_nonneg (α:=ℝ) M]
  have o := (mul_le_mul_of_nonneg_right kt (sq_nonneg (radial T))).trans_eq
    (radialSquare (zero_lt_one.trans_le t))
  refine (w K _ _ j fit.nn fit.small o).trans ?_
  rw [walkLog,exp_add,exp_log (entryPos hp t _),mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (entryPos hp t M).le
  rw [exp_le_exp,walkBill,distance]
  have r : radial T * startHeight T M ≤ reserve T*(log T+M) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ fit.nn) (sh M)
    have s : 0 < CapHistory.slack := by
      unfold CapHistory.slack CapHistory.toll;linarith [log_pos (by norm_num : (1:ℝ)<45),TripleEntropy.cpos]
    linarith [Nat.cast_nonneg (α:=ℝ) M,TripleEntropy.gp0]
  have a1 := part1 K (Nat.cast_nonneg _)
  have a2 := part2 K (Nat.cast_nonneg _)
  rw [show intrinsic v * root3 (centre v) = airyCost v from
    div_mul_cancel₀ _ (rootPos (positiveCentre h)).ne'] at a1
  linarith only [a1,a2,r]

end
end TripleBend
#print axioms TripleBend.tightWalk
