import BendAllow
namespace TripleBend
open Real CapHistory Tangent
noncomputable section

def fixedFee (w B x : ℝ) :=
  radiusCost (radBound w x) * exp ((B+log 3-log w)/8) * visitFee w +
    exp 1 * missCost w 0 0 + 1

def extras (w B x : ℝ) := fixedFee w B x * exp 14 * lossTwo x * (8+x)

open TripleBend.Small in
theorem extrasSmall (w B : ℝ) : Small (extras w B) := by
  have p : Small (radBound w) := (const _).add linear
  have q : Small (fun x => radiusCost (radBound w x)) :=
    (const 30).mul ((const 1).add ((const (63/50)).mul
      (show Small (fun x => 2*radBound w x ^ 3/3) by
        simp only [div_eq_mul_inv]; exact ((const 2).mul (p.pow 3)).mul (const _))))
  have e : Small (fixedFee w B) := ((((q.mul (const _)).mul (const _)).add
    (const _)).add (const 1))
  exact ((e.mul (const _)).mul lossSmall).mul ((const 8).add linear)

variable {T w : ℝ} {N : ℕ}

lemma missFactor (w m : ℝ) :
    missCost w 0 m = missCost w 0 0 * exp (-m/8) := by
  rw [missCost,missCost,mul_assoc _ (exp _),←exp_add]
  congr 2
  ring

lemma tariffBound (hw : 0 < w) (t : 1 ≤ T) (mid : Middle T N) (M : ℕ) (B : ℝ)
    {δ : ℝ} (hd : δ ≤ 1) :
    tariff w M B δ 0 N ≤ fixedFee w B (log T+M) * exp (-M/8) := by
  have m : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have e : 0 ≤ w+allowance N M := add_nonneg hw.le (allowanceNN _ m)
  have r : radiusCost (w+allowance N M) ≤ radiusCost (radBound w (log T+M)) := by
    have a := allowanceBound t mid M w
    unfold radiusCost
    gcongr
  rw [tariff,scale,fixedFee,add_mul,add_mul,one_mul,missFactor,
    ← mul_assoc (exp δ),mul_right_comm _ (exp (-↑M/8)) (visitFee w)]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r (exp_pos _).le)
        (visitPos hw)) (exp_pos _).le)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd) (missCostNN hw _ _)) (exp_pos _).le)) le_rfl

theorem overheadBound (hw : 0 < w) (t : 1 ≤ T) (z : 1 ≤ log T)
    (mid : Middle T N) (M : ℕ) (B : ℝ) :
    overhead B w (soften T) (slackWidth T) (startHeight T M) N M ≤
      extras w B (log T+M) * exp (-M/8) := by
  have p : 0 < log T := by linarith
  have d : 8*soften T ≤ 1 := by unfold soften;field_simp;linarith
  have e := flatFactor z
  have s := secondPos (show 0 < soften T by unfold soften; positivity)
  have r := tariffBound hw t mid M B d
  have u := (exp_pos _).le.trans (tariffFloor hw (Nat.cast_nonneg M) B (8*soften T) 0 N)
  have y : secondLoss (soften T) ≤ lossTwo (log T+M) := by
    rw [lossExact z]
    exact lossMono p.le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have a : 1+startHeight T M ≤ 8+(log T+M) := by
    unfold startHeight slackWidth;linarith
  refine le_trans (mul_le_mul
    (mul_le_mul (mul_le_mul r e (sq_nonneg _) (u.trans r)) y s.le
      (mul_nonneg (u.trans r) (exp_pos _).le))
    a (add_nonneg zero_le_one (startPos t M))
      (mul_nonneg (mul_nonneg (u.trans r) (exp_pos _).le) (s.le.trans y))) ?_
  unfold extras
  exact le_of_eq (by ring)

end
end TripleBend
#print axioms TripleBend.extrasSmall
#print axioms TripleBend.overheadBound
