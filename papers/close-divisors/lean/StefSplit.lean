import StefJoin
namespace StefGrid
open Real Filter Topology StefOrder StefWalk
noncomputable section

lemma pow_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    x^(k+1) + (k+1:ℝ)*y*x^k ≤ (x+y)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+y)]
    push_cast
    have m := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    have r : 0 ≤ (k+1:ℝ)*y^2*x^k := by positivity
    simp only [pow_succ] at m ⊢
    nlinarith only [m,r]

lemma splitmass {v h : ℝ} (hh : 0 ≤ h) (hv : h ≤ v) (k : ℕ) :
    exp (-b0*h) * mass (b0*(v-h)) (k+1) +
    b0*h*exp (-b0*h) * mass (b0*(v-h)) k ≤ mass (b0*v) (k+1) := by
  have a := pow_step (mul_nonneg bpos.le (sub_nonneg.mpr hv)) (mul_nonneg bpos.le hh) k
  rw [show b0*(v-h)+b0*h = b0*v by ring] at a
  have b := mul_le_mul_of_nonneg_left a (exp_pos (-(b0*v))).le
  have e : exp (-(b0*v)) = exp (-b0*h)*exp (-(b0*(v-h))) := by
    rw [← exp_add];congr 1;ring
  have r := div_le_div_of_nonneg_right b
    (show (0:ℝ) ≤ ((k+1).factorial:ℝ) by positivity)
  unfold mass
  rw [e] at r ⊢
  apply le_trans _ r
  rw [Nat.factorial_succ]
  push_cast
  apply le_of_eq
  field_simp

def penalty (y : ℝ) := if 0 ≤ y then (1:ℝ)/1000 else 0
def term (n : ℕ) (v y : ℝ) (k : ℕ) := mass (b0*v) k * path n (loc v y k) (top y y)

lemma prior (n : ℕ) (x y : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    exp (-(penalty y*h)) * path n x (top (y-h) (y-h)) ≤ path n x (top y y) := by
  let e := if 0 ≤ y then h else 0
  have ee : 0 ≤ e := by unfold e;split <;> linarith
  have a : top (y-h) (y-h) ≤ top x (top (y-h) (y-h)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have j : top y y ≤ top x (top (y-h) (y-h)) + e := by
    simp only [top,max_self] at *
    unfold e
    split_ifs with k
    · rw [max_eq_right k]
      linarith [le_max_right (0:ℝ) (y-h)]
    rw [max_eq_left (le_of_not_ge k)]
    linarith [le_max_left (0:ℝ) (y-h)]
  have m := path_cmp n (d:=0) le_rfl ee x x (by simp) (by linarith) j
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  have z : penalty y*h = 1/1000*(0+e) := by unfold penalty e;split <;> ring
  rw [z]
  exact m

lemma prior_one (n : ℕ) (x y : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    exp (-(1/1000*h)) * path n x (top (y-h+log 3) (y-h+log 3)) ≤ path n x (top y y) := by
  have r : top (y-h+log 3) (y-h+log 3) ≤ top x (top (y-h+log 3) (y-h+log 3)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have j : top y y ≤ top x (top (y-h+log 3) (y-h+log 3)) + h := by
    simp only [top,max_self] at *
    apply max_le
    · linarith [le_max_left (0:ℝ) (y-h+log 3)]
    linarith [le_max_right (0:ℝ) (y-h+log 3),log_three_gt_d9]
  have m := path_cmp n (d:=0) le_rfl hh x x (by simp) (by linarith) j
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  simpa using m

def zeroK (y h : ℝ) := exp (-(penalty y*h))*exp (-b0*h)
def oneK (h : ℝ) := b0*h*exp (-(1/1000*h))*exp (-b0*h)

lemma no_jumps (n : ℕ) (y : ℝ) {v h : ℝ} (hh : 0 ≤ h) (hv : h ≤ v) (k : ℕ) :
    zeroK y h * term n (v-h) (y-h) k ≤
      exp (-b0*h) * mass (b0*(v-h)) k * path n (loc v y k) (top y y) := by
  have l := prior n (loc v y k) y hh
  have r := mul_le_mul_of_nonneg_left l
    (mul_nonneg (exp_pos (-b0*h)).le (mn (mul_nonneg bpos.le (sub_nonneg.mpr hv)) k))
  unfold term zeroK
  rw [show loc (v-h) (y-h) k = loc v y k by unfold loc;ring]
  exact le_trans (le_of_eq (by ring)) r

lemma termstep (n : ℕ) (y : ℝ) {v h : ℝ} (hh : 0 ≤ h) (hv : h ≤ v) (k : ℕ) :
    zeroK y h * term n (v-h) (y-h) (k+1) + oneK h * term n (v-h) (y-h+log 3) k
      ≤ term n v y (k+1) := by
  have e := no_jumps n y hh hv (k+1)
  have r := mul_le_mul_of_nonneg_left (prior_one n (loc v y (k+1)) y hh)
    (mul_nonneg (mul_nonneg (mul_nonneg bpos.le hh) (exp_pos (-b0*h)).le)
      (mn (mul_nonneg bpos.le (sub_nonneg.mpr hv)) k))
  have d := mul_le_mul_of_nonneg_right (splitmass hh hv k)
    (path_bds n (loc v y (k+1)) (top y y)).1.le
  apply le_trans (add_le_add e (le_trans _ r))
  · rw [← add_mul];exact d
  unfold oneK term
  rw [show loc (v-h) (y-h+log 3) k = loc v y (k+1) by unfold loc;push_cast;ring]
  exact le_of_eq (by ring)

theorem chunk_split (n : ℕ) (y : ℝ) {v h : ℝ} (hh : 0 ≤ h) (hv : h ≤ v) :
    zeroK y h * chunk n (v-h) (y-h) + oneK h * chunk n (v-h) (y-h+log 3)
      ≤ chunk n v y := by
  have sm (u : ℝ) (hu : 0 ≤ u) (z : ℝ) : Summable (term n u z) :=
    path_sum _ hu _ _
  have g := sm v (hh.trans hv) y
  have a := (sm _ (sub_nonneg.mpr hv) (y-h)).mul_left (zeroK y h)
  have b := (sm _ (sub_nonneg.mpr hv) (y-h+log 3)).mul_left (oneK h)
  change zeroK y h * (∑' k, term n (v-h) (y-h) k) +
    oneK h * (∑' k, term n (v-h) (y-h+log 3) k) ≤ ∑' k, term n v y k
  rw [← tsum_mul_left,← tsum_mul_left,a.tsum_eq_zero_add,g.tsum_eq_zero_add,add_assoc]
  have atail := a.comp_injective (add_left_injective (1:ℕ))
  have gtail := g.comp_injective (add_left_injective (1:ℕ))
  apply add_le_add
  · apply (no_jumps n y hh hv 0).trans
    have k : exp (-b0*h) * mass (b0*(v-h)) 0 = mass (b0*v) 0 := by
      simp only [mass,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,← exp_add]
      congr 1;ring
    rw [k];exact le_rfl
  · simp only [Function.comp_def] at atail gtail
    rw [← atail.tsum_add b]
    exact (atail.add b).tsum_le_tsum (termstep _ _ hh hv) gtail

end
end StefGrid
#print axioms StefGrid.chunk_split
