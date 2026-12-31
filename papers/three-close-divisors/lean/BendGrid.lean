import GammaExit
import AiryTilt
namespace TripleBend
open Tangent Real MeasureTheory Set Finset
noncomputable section

abbrev Rates := ℕ → ℝ

def level (l : Rates) (A : ℝ) (i : ℕ) := (∑ j ∈ range i, 1/l j) - A
def wall (l : Rates) (A : ℝ) : Wall := fun i => level l A (i+1)

@[simp] lemma zeroLevel (l : Rates) (A : ℝ) : level l A 0 = -A := by simp [level]

lemma stepLevel (l : Rates) (A : ℝ) (i : ℕ) :
    level l A (i+1) = level l A i + 1/l i := by
  rw [level,level,sum_range_succ];ring

variable {l : Rates} {η v : ℝ}

lemma boundsLeft (p : ∀ i, 0 < l i) (m : Monotone l) (A : ℝ) (i j : ℕ) (h : i ≤ j) :
    level l A i ≤ level l A j + ((i:ℝ)-j)*(l j)⁻¹ := by
  have u (k : ℕ) (a : i ≤ k) (b : k ≤ j) :
      level l A i + ((k:ℝ)-i)*(l j)⁻¹ ≤ level l A k := by
    induction k, a using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      rw [stepLevel,Nat.cast_succ]
      have e := one_div_le_one_div_of_le (p k) (m (by omega : k ≤ j))
      rw [one_div (l j)] at e
      linarith only [ih (by omega),e]
  linarith only [u j h le_rfl]

lemma boundsRight (p : ∀ i, 0 < l i) (m : Monotone l) (A : ℝ) (i j : ℕ) (h : i ≤ j) :
    level l A j ≤ level l A i + ((j:ℝ)-i)*(l i)⁻¹ := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j h ih =>
    rw [stepLevel,Nat.cast_succ]
    have e := one_div_le_one_div_of_le (p i) (m h)
    rw [one_div (l i)] at e
    linarith only [ih,e]

theorem gridBarrier (m : Monotone l) (he : 0 < η) (v1 : v ≤ 1)
    (lo : 2*η ≤ l 0) (hi : ∀ i, l i ≤ v) (A : ℝ) :
    Barrier v η (wall l A) := by
  have r (i) : 2*η ≤ l i := lo.trans (m (Nat.zero_le _))
  have p (i) : 0 < l i := by linarith [r i]
  refine ⟨he,v1,?_,?_⟩
  · apply monotone_nat_of_le_succ
    intro n
    rw [wall,wall,stepLevel _ _ (n+1)]
    exact le_add_of_nonneg_right (one_div_pos.mpr (p _)).le
  intro i
  refine ⟨l (i+1),r _,hi _,fun j => ?_⟩
  unfold wall
  rw [show (j:ℝ)-i=((j+1:ℕ):ℝ)-((i+1:ℕ):ℝ) by push_cast;ring]
  rcases le_total j i with h|h
  · exact boundsLeft p m A _ _ (by omega)
  exact boundsRight p m A _ _ (by omega)

end
end TripleBend
#print axioms TripleBend.gridBarrier
