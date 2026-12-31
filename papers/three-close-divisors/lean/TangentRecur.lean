import TangentPair
namespace Tangent
open Real MeasureTheory Set
noncomputable section

variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}

theorem massStep (b : Wall) (V : ℝ → ℝ) (n : ℕ) :
    mass b V (n+1) = after (b 0) (mass (slide b 1) V n) := by
  rw [mass]
  simpa using congrArg (after (b 0)) (suffixMass b V n 0).symm

theorem singleStep (b : Wall) (V : ℝ → ℝ) (d : ℝ) (n : ℕ) :
    single b V d (n+1) = after (b 0) (fun y =>
      stamp b d 0 y * mass (slide b 1) V n y + single (slide b 1) V d n y) := by
  have e : slide (singleReward b V d (n+1)) 1 = singleReward (slide b 1) V d n := by
    funext i y
    unfold singleReward
    simp only [slide,stamp]
    rw [show n+1-(1+i+1)=n-(i+1) by omega]
    rw [show slide (slide b 1) (i+1) = slide b (1+(i+1)) by funext k; simp [slide, Nat.add_assoc], Nat.add_assoc]
  have k := scanDrop (singleReward b V d (n+1)) b 1 n 0
  rw [e,Nat.add_zero] at k
  rw [single,scan,←k,single]
  simp [singleReward]

theorem pairsStep (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) :
    pairs b V η (n+1) = after (b 0) (fun y =>
      stamp b (8*η) 0 y * single (slide b 1) V (4*η) n y + pairs (slide b 1) V η n y) := by
  have e : slide (pairReward b V η (n+1)) 1 = pairReward (slide b 1) V η n := by
    funext i y
    unfold pairReward
    simp only [slide,stamp]
    rw [show n+1-(1+i+1)=n-(i+1) by omega]
    rw [show slide (slide b 1) (i+1) = slide b (1+(i+1)) by funext k; simp [slide, Nat.add_assoc], Nat.add_assoc]
  have k := scanDrop (pairReward b V η (n+1)) b 1 n 0
  rw [e,Nat.add_zero] at k
  rw [pairs,scan,←k,pairs]
  simp [pairReward]

lemma stampAnti (b : Wall) (i : ℕ) (y : ℝ) {u w : ℝ} (le : u ≤ w) :
    stamp b w i y ≤ stamp b u i y :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) (le_max_left ..))

def control (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) (A t : ℝ) :=
  A^2 * mass b V n t + (2*A+1)*single b V (4*η) n t + 2*pairs b V η n t

def pointCost (A m u d : ℝ) := A^2*m + (2*A+1)*u + 2*d

lemma pointStep {A x X m : ℝ} (u d : ℝ) (pos : 0 ≤ A) (n : 0 ≤ x)
    (l : x ≤ X) (r : x ≤ 1) (p : 0 ≤ m) :
    pointCost (A+x) m u d ≤ pointCost A m (X*m+u) (x*u+d) := by
  have k := mul_le_of_le_one_right n r
  have z := mul_le_mul_of_nonneg_right
    (show 2*A*x+x^2 ≤ (2*A+1)*X by nlinarith [mul_le_mul_of_nonneg_left l pos]) p
  unfold pointCost
  linarith only [z]

def nextCost (b : Wall) (V : ℝ → ℝ) (η : ℝ) (n : ℕ) (A y : ℝ) :=
  let b' := slide b 1
  let m := mass b' V n y
  let u := single b' V (4*η) n y
  let d := pairs b' V η n y
  pointCost A m (stamp b (4*η) 0 y * m + u) (stamp b (8*η) 0 y * u + d)

lemma controlAt (h : EndLaw v η V) (b : Wall) (n : ℕ) {A : ℝ} (pos : 0 ≤ A) (y : ℝ) :
    control (slide b 1) V η n (A+stamp b (8*η) 0 y) y ≤ nextCost b V η n A y :=
  pointStep _ _ pos (exp_pos _).le (stampAnti b 0 y (by linarith [h.pos] : 4*η ≤ 8*η))
    (stampLe b (mul_nonneg (by norm_num) h.pos) 0 y) ((massEnv' h (slide b 1) n).nn y)

lemma controlNN (h : EndLaw v η V) (b : Wall) (n : ℕ) {A : ℝ} (pos : 0 ≤ A) (y : ℝ) :
    0 ≤ control b V η n A y := by
  have m := (massEnv' h b n).nn y
  have u := (singleEnv h b (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) h.pos) n).nn y
  have d := (pairsEnv h b n).nn y
  unfold control
  positivity

end
end Tangent
#print axioms Tangent.singleStep
#print axioms Tangent.pairsStep
