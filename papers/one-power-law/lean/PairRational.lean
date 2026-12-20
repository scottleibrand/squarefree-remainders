import PairLines

/-! Dirichlet approximation on the rational grid. The error in the
integer line equation is rounded down after controlling it over ℝ. -/
namespace PairBound
open Finset
noncomputable section

def Point.U (p : Point) : ℝ := (p.u:ℝ)/p.v
def Point.V (p : Point) : ℝ := (p.r:ℝ)/p.s
def bucket (Y : ℕ) (p : Point) : ℕ := ⌊(Y:ℝ)^2*p.U⌋₊

def fits (Y i : ℕ) (q : ℚ) : Prop :=
  q.den ≤ Y ∧ |(q.den:ℤ)*i - q.num*(Y:ℤ)^2| ≤ Y

lemma fit_exists (Y i : ℕ) (yp : 0 < Y) : ∃ q : ℚ, fits Y i q := by
  obtain ⟨q,e,d⟩ := Real.exists_rat_abs_sub_le_and_den_le ((i:ℝ)/Y^2) yp
  refine ⟨q,d,?_⟩
  have bp := q.den_pos
  rw [Rat.cast_def,div_sub_div _ _ (by positivity : (Y:ℝ)^2 ≠ 0) (by positivity : (q.den:ℝ) ≠ 0),
    abs_div,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2*q.den)] at e
  have mul := (div_le_div_iff₀ (by positivity) (by positivity)).mp e
  have l : (Y:ℝ)^2*q.den ≤ (Y:ℝ)*((Y+1)*q.den) := by
    nlinarith [show (0:ℝ) ≤ (Y:ℝ)*q.den by positivity]
  have r := le_of_mul_le_mul_right (mul.trans (by simpa using l)) (by positivity)
  rw [mul_comm (i:ℝ),mul_comm ((Y:ℝ)^2) (q.num:ℝ)] at r
  exact_mod_cast r

def approx (Y i : ℕ) : ℚ :=
  if h : 0 < Y then (fit_exists Y i h).choose else 0

lemma good {Y : ℕ} (yp : 0 < Y) (i : ℕ) : fits Y i (approx Y i) := by
  simpa [approx,yp] using (fit_exists Y i yp).choose_spec

lemma reduced (q : ℚ) : IsCoprime (q.den:ℤ) q.num := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
  exact q.reduced.symm

variable {W Y i : ℕ} {q : ℚ} {p : Point}

lemma bucket_close (nonneg : 0 ≤ p.U) (key : bucket Y p = i) :
    |(Y:ℝ)^2*p.U-i| ≤ 1 := by
  rw [← key,bucket]
  have f := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p.U by positivity)
  have d := Nat.lt_floor_add_one ((Y:ℝ)^2*p.U)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma bucket_spread {p' : Point} (yp : 0 < Y) (nonneg : 0 ≤ p.U)
    (nonneg' : 0 ≤ p'.U) (key : bucket Y p = bucket Y p') :
    |p.U-p'.U| ≤ 1/(Y:ℝ)^2 := by
  have l := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p.U by positivity)
  have u := Nat.lt_floor_add_one ((Y:ℝ)^2*p.U)
  have l' := Nat.floor_le (show 0 ≤ (Y:ℝ)^2*p'.U by positivity)
  have u' := Nat.lt_floor_add_one ((Y:ℝ)^2*p'.U)
  unfold bucket at key
  rw [key] at l u
  rw [le_div_iff₀ (by positivity)]
  have id : |p.U-p'.U| *(Y:ℝ)^2 = |(p.U-p'.U)*(Y:ℝ)^2| := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2)]
  rw [id]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma line_bound (yp : 0 < Y) (fq : fits Y i q) (vp : 0 < p.v) (v : p.v ≤ W)
    (nonneg : 0 ≤ p.U) (key : bucket Y p = i) :
    |line q.num q.den p| ≤ (↑(2*W/Y:ℕ):ℤ) := by
  have a := bucket_close nonneg key
  have e : |(q.den:ℝ)*i - q.num*(Y:ℝ)^2| ≤ Y := by exact_mod_cast fq.2
  have e₁ := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) q.den)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den),← abs_mul,mul_one,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.den)] at e₁
  have l := (abs_add_le _ _).trans (add_le_add e₁ e)
  have b : (q.den:ℝ) ≤ Y := by exact_mod_cast fq.1
  have lb : |(Y:ℝ)^2*((q.den:ℝ)*p.U-q.num)| ≤ 2*(Y:ℝ) := by
    rw [show (Y:ℝ)^2*((q.den:ℝ)*p.U-q.num) =
      q.den*((Y:ℝ)^2*p.U-i)+((q.den:ℝ)*i-q.num*(Y:ℝ)^2) by ring]
    linarith
  have g := mul_le_mul_of_nonneg_right lb (show 0 ≤ (p.v:ℝ) by positivity)
  rw [← abs_of_pos (show 0 < (p.v:ℝ) by positivity),← abs_mul] at g
  have id : (Y:ℝ)^2*((q.den:ℝ)*p.U-q.num)*p.v =
      (Y:ℝ)^2*(line q.num q.den p:ℝ) := by
    unfold Point.U line
    push_cast
    field_simp
  rw [id,abs_mul,abs_of_pos (by positivity : (0:ℝ) < (Y:ℝ)^2),
    abs_of_pos (show 0 < (p.v:ℝ) by positivity)] at g
  have vw : (p.v:ℝ) ≤ W := by exact_mod_cast v
  have d : |(line q.num q.den p:ℝ)| *Y ≤ 2*(W:ℝ) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (Y:ℝ))
    nlinarith [mul_le_mul_of_nonneg_left vw (Nat.cast_nonneg (α:=ℝ) Y)]
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  apply (Nat.le_div_iff_mul_le yp).mpr
  have j : |line q.num q.den p| *(Y:ℤ) ≤ 2*(W:ℤ) := by exact_mod_cast d
  rw [← Int.natCast_natAbs] at j
  exact_mod_cast j

end
end PairBound
