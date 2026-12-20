import PairParabola
import PairCross

/-! The geometric estimates require just four natural-number inequalities.
They will be checked separately for each power range. -/
namespace PairBound
noncomputable section

structure Scale (R X Q V Y : ℕ) : Prop where
  large : 4 ≤ R
  xp : 0 < X
  yp : 0 < Y
  close : R^5*Y^2 ≤ X
  curv : X ≤ Y^4
  tiny : 16*R^17*(Q*V)^4 < X*Y^6
  sep : 2*R^6*Q^2 < X

def err (R X : ℕ) : ℝ := (R:ℝ)^5 / X
def step (Y : ℕ) : ℝ := 1 / (Y:ℝ)^2

variable {R X Q V Y : ℕ}

lemma Scale.real (s : Scale R X Q V Y) : (4:ℝ) ≤ R := by exact_mod_cast s.large

lemma Scale.close' (s : Scale R X Q V Y) : err R X ≤ step Y := by
  have xp := s.xp
  have yp := s.yp
  unfold err step
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast s.close

lemma Scale.curv' (s : Scale R X Q V Y) : ((R:ℝ)^2*step Y)^2 ≤ err R X := by
  have xp := s.xp
  have yp := s.yp
  have le : (R:ℝ)^4 ≤ (R:ℝ)^5 := pow_le_pow_right₀ (by linarith [s.real]) (by decide)
  have hi : (X:ℝ) ≤ (Y:ℝ)^4 := by exact_mod_cast s.curv
  unfold err step
  field_simp
  linarith [mul_le_mul le hi (Nat.cast_nonneg (α:=ℝ) X) (by positivity)]

lemma Scale.tiny' (s : Scale R X Q V Y) :
    4*((R:ℝ)^2*((R:ℝ)^2*step Y))^3*(4*err R X)*((Q:ℝ)*V)^4 < 1 := by
  have xp := s.xp
  have yp := s.yp
  have u : 16*(R:ℝ)^17*((Q:ℝ)*V)^4 < (X:ℝ)*Y^6 := by exact_mod_cast s.tiny
  unfold step err
  field_simp
  linarith

lemma Scale.sep' (s : Scale R X Q V Y) : (R:ℝ)*(2*err R X)*(Q:ℝ)^2 < 1 := by
  have xp := s.xp
  have u : 2*(R:ℝ)^6*(Q:ℝ)^2 < X := by exact_mod_cast s.sep
  unfold err
  field_simp
  linarith

end
end PairBound
