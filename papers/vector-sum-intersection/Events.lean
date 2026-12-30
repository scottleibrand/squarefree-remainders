import Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
noncomputable section
open Finset Equiv
namespace Two
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

def val (p : Perm V) (v : V) : ℕ := (Fintype.equivFin V (p v)).val
theorem diff (p : Perm V) {a b : V} (ab : a ≠ b) : val p a ≠ val p b :=
  fun e => ab (p.injective ((Fintype.equivFin V).injective (Fin.ext e)))

def ordered (A B : Finset V) (p : Perm V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a ≠ b → val p a < val p b

open scoped Classical in
def event (A B : Finset V) := univ.filter (ordered A B)
@[simp] theorem ev (A B : Finset V) (p : Perm V) : p ∈ event A B ↔ ordered A B p := by
  classical
  simp [event]

theorem cover (A B : Finset V) (a b c d e f : Perm V)
    (covered : ∀ p : Perm V, ordered A B (p*a) ∨ ordered A B (p*b) ∨
        ordered A B (p*c) ∨ ordered A B (p*d) ∨ ordered A B (p*e) ∨ ordered A B (p*f)) :
    Fintype.card (Perm V) ≤ (event A B).card * 6 := by
  classical
  let T : Finset (Perm V) := {a,b,c,d,e,f}
  have sub : (univ : Finset (Perm V)) ⊆
      T.biUnion (fun s => (event A B).image (fun p => p*s⁻¹)) := by
    intro p _
    have aux (s : Perm V) (m : s ∈ T) (h : ordered A B (p*s)) :
        p ∈ T.biUnion (fun s => (event A B).image (fun p => p*s⁻¹)) :=
      mem_biUnion.mpr ⟨s,m,mem_image.mpr ⟨p*s,(ev ..).mpr h,by simp⟩⟩
    rcases covered p with h|h|h|h|h|h <;> exact aux _ (by simp [T]) h
  have bound : T.card ≤ 6 := by
    unfold T
    have step (x : Perm V) (U : Finset (Perm V)) (n : ℕ) (h : U.card ≤ n) : (insert x U).card ≤ n+1 := (card_insert_le _ _).trans (by omega)
    repeat' apply step
    simp
  rw [← card_univ]
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _s ∈ T, (event A B).card := sum_le_sum fun _ _ => card_image_le
    _ = (event A B).card * T.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ bound

set_option maxHeartbeats 1200000 in
theorem four (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Fintype.card (Perm V) ≤ (event {a,b} {c,d}).card * 6 := by
  apply cover _ _ 1 (swap a c) (swap a d) (swap b c) (swap b d) (swap a c * swap b d)
  intro p
  have h1 := diff p ab
  have h2 := diff p ac
  have h3 := diff p ad
  have h4 := diff p bc
  have h5 := diff p bd
  have h6 := diff p cd
  have tr (i : V) (s : Perm V) : val (p*s) i = val p (s i) := rfl
  simp [ordered, tr,ab,ac,ad,bc,bd,cd,ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm,swap_apply_def]
  omega

theorem three (a b c : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Fintype.card (Perm V) ≤ (event {a,b} {b,c}).card * 6 := by
  apply cover _ _ 1 (swap a b) (swap a c) (swap b c) (swap a b * swap b c) (swap b c * swap a b)
  intro p
  have h1 := diff p ab
  have h2 := diff p ac
  have h3 := diff p bc
  have tr (i : V) (s : Perm V) : val (p*s) i = val p (s i) := rfl
  simp [ordered,tr,ab,ac,bc,ab.symm,ac.symm,bc.symm,swap_apply_def]
  omega
end Two
