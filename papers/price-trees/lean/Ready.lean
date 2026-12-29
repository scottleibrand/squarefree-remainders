import Charts

/-! A block is reusable if it passes all its isolated tests and pays
for its own entrance at the permitted ratio five. -/
namespace Ties
open Finset Real
noncomputable section
variable {a b r : Word} {S V : Finset Word} {C : Set (Finset Word)}
  {p q : Word → ℝ} {t : ℝ} {n : ℕ}

def door : Word := [false]

def CoversEntry (p : Word → ℝ) (a : Word) (V : Finset Word) :=
  ∀ T ⊆ V, Rooted a T → 0 ≤ cost p T

structure Ready (p : Word → ℝ) (n : ℕ) : Prop where
  G : Growth p
  one : p door = 1
  entry : bonus p door = log 2 / 5
  paid : CoversEntry p door (hang door (nodes n))
  tests : AllTests p (hang door (nodes n))

lemma zero_cost (p : Word → ℝ) : cost p ∅ = 0 := by
  rw [cost,surplus,Priority.as_set,sum_empty,Prod.fst_zero]

lemma Calibrated.ready (A : Calibrated p door (hang door (nodes n)) C) : Ready p n := by
  have x := A.connector (by simp [door])
  refine ⟨A.grows,A.root,x,?_,A.branches (hang_tree.mpr (nodes_tree n))⟩
  intro T h u
  rcases T.eq_empty_or_nonempty with e|v
  · exact e.symm ▸ (zero_cost _).ge
  apply le_trans _ (A.floor T h u v)
  have d : p ([]++[false]) = 5*p [] := by
    rw [show door = []++[false] by rfl,bonus_child] at x
    have a : p ([]++[false]) = 1 := A.root
    have b : p [] = 1/5 := mul_left_cancel₀ (log_pos (by norm_num : (1:ℝ)<2)).ne'
      (x.trans (by ring))
    rw [a,b]; norm_num
  have up := upper_ratio A.grows (S:=∅) (i:=[]) (b:=false) (by simp) d
  rw [zero_cost,insert_empty_eq] at up
  exact up

theorem Replica.paid (H : Growth p) (G : Growth q) (f : Replica p q a b S t)
    (ht : 0 < t) (en : bonus q b = t*bonus p a)
    (k : CoversEntry p a (hang a S)) : CoversEntry q b (hang b S) := by
  intro T sub h
  rcases T.eq_empty_or_nonempty with e|v
  · exact e.symm ▸ (zero_cost _).ge
  let Q := Priority.basic q
  obtain ⟨u,m,y,_⟩ := outside_view h v (Q.as_set T)
  have e : hang b u.toFinset = T := by rw [←place_set,←m,Q.as_set]
  rw [←e] at sub
  have z := hang_subset.mp sub
  have d : Replica p q a b u.toFinset t := fun _ x => f _ (z x)
  have g := Q.sorted T
  rw [m] at g
  rw [sorted_value G g ((place_set _ _).trans e),d.preserves ht y en,←sorted_value H (d.sorted ht g) (place_set a u)]
  exact mul_nonneg ht.le (k _ (hang_subset.mpr z) (hang_tree.mpr y))

#print axioms Calibrated.ready
#print axioms Replica.paid
end
end Ties
