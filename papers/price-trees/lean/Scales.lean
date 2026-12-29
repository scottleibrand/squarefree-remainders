import FiniteReduction

/-! A common clock for comparable rooted tests. The location of the tie
within its buffer can vary, and the time step shared by the buffers need
only be within a factor of two of the chosen scale. -/

namespace Ties
open Finset
noncomputable section

structure Scale (p : Word → ℝ) where
  tick : Word → ℝ
  pos : ∀ w, 0 < tick w
  price : ∀ w, 0 < p w
  low : ℕ → ℝ
  low_pos : ∀ n, 0 < low n
  near : ∀ x y, p y ≤ 5*p x → low 1 * tick x ≤ tick y
  below : ∀ x y, x <+: y → tick y ≤ tick x
  reach : ∀ x y n, y ∈ ball x n → low n * tick x ≤ tick y
  tail : ∀ ε > 0, ∃ n : ℕ, ∀ x y, x <+: y →
    x.length+n < y.length → tick y ≤ ε * tick x

variable {p : Word → ℝ}

def offsetWord (p : Word → ℝ) (r : Word) (B D : ℕ) : Word := by
  classical
  exact if h : ∃ u : Word, u.length = B ∧ Tied p D (r++u) then
    Classical.choose h else List.replicate B false

def center (p : Word → ℝ) (r : Word) (B D : ℕ) := r ++ offsetWord p r B D

lemma offset_length (p : Word → ℝ) (r : Word) (B D : ℕ) :
    (offsetWord p r B D).length = B := by
  unfold offsetWord
  split
  · rename_i h; exact (Classical.choose_spec h).1
  simp

lemma center_mem (p : Word → ℝ) (r : Word) (B D : ℕ) : center p r B D ∈ ball r B :=
  ball_mem.mpr ⟨List.prefix_append _ _,by simp [center,offset_length]⟩

lemma center_selected {r : Word} {B D : ℕ}
    (h : ∃ u : Word, u.length = B ∧ Tied p D (r++u)) : Tied p D (center p r B D) := by
  unfold center offsetWord
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).2

structure Design where
  a : ℝ
  η : ℝ
  a_pos : 0 < a
  a_top : 2*a ≤ 1
  η_pos : 0 < η
  η_top : η ≤ 1

namespace Design
variable (D : Design)

def start := D.η * D.a / 16
def tol := D.η * D.a / 4

lemma start_pos : 0 < D.start := div_pos (mul_pos D.η_pos D.a_pos) (by norm_num)
lemma start_small : D.start ≤ D.a := by
  unfold start
  nlinarith [D.a_pos,D.η_top]

/-- All these sizes are fixed before choosing the number of bits m.
c is the lower ratio of the center clock to the buffer clock. -/
structure Resolution (D : Design) (J : ℕ) (c : ℝ) where
  h : ℝ
  K : ℕ
  positive : 0 < h
  short : 24*J*h < D.η*D.a*c
  long : 1 ≤ K*h

theorem resolve (J : ℕ) {c : ℝ} (hc : 0 < c) : Nonempty (Resolution D J c) := by
  let q := D.η*D.a*c
  have hq : 0 < q := mul_pos (mul_pos D.η_pos D.a_pos) hc
  let h := q/(24*J+1)
  have hp : 0 < h := by unfold h; positivity
  obtain ⟨K,hk⟩ := exists_nat_gt (1/h)
  refine ⟨h,K,hp,?_,(div_le_iff₀ hp).mp hk.le⟩
  have e : (24*J+1)*h = q := mul_div_cancel₀ q (by positivity)
  change 24*J*h < q
  linarith

def resolutionData {J c} (R : Resolution D J c) {t u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : c*u ≤ v) (hhi : v ≤ u) (ht : t ∈ Set.Icc (R.h*u) (2*(R.h*u))) :
    PulseData J R.K t where
  a := D.a*v
  b := 2*(D.a*v)
  H := v
  ε := D.start*v
  δ := D.tol
  η := D.η
  gap := (mul_pos R.positive hu).trans_le ht.1
  start := mul_pos D.start_pos hv
  early := mul_le_mul_of_nonneg_right D.start_small hv.le
  width := by linarith [mul_pos D.a_pos hv]
  last := by linarith [mul_le_mul_of_nonneg_right D.a_top hv.le]
  time := by
    have h := mul_le_mul_of_nonneg_right R.long hu.le
    have s := mul_le_mul_of_nonneg_left ht.1 (Nat.cast_nonneg (α:=ℝ) R.K)
    linarith
  tol := div_nonneg (mul_pos D.η_pos D.a_pos).le (by norm_num)
  mag := D.η_pos.le
  high := D.η_top
  room := by
    unfold start tol
    have q := mul_lt_mul_of_pos_right R.short hu
    have r := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg (α:=ℝ) J)
    have s := mul_le_mul_of_nonneg_left hlo (mul_pos D.η_pos D.a_pos).le
    linarith [mul_pos (mul_pos D.η_pos D.a_pos) hv]

end Design

#print axioms Design.resolve
end
end Ties
