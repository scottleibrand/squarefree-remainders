import Stef

namespace Triple
open Finset
/-- Each index can occur in the first, second or third subset.
Record first minus second and third minus first. -/
def digit (s : ℤ) : Finset ℤ :=
  if s = 0 then {-1,0,1} else if s = 1 then {-1,0} else {0,1}

theorem allowed (s d : ℤ) :
    (s ∈ ({-1,0,1} : Finset ℤ) ∧ d ∈ digit s) ↔
    ∃ x y z : Bool, s = (x.toNat : ℤ) - y.toNat ∧ d = (z.toNat : ℤ) - x.toNat := by
  simp [digit, Bool.exists_bool]
  split_ifs <;> simp <;> omega

theorem sizes (s : ℤ) : (digit s).card = if s = 0 then 3 else 2 := by
  unfold digit
  split_ifs <;> decide

/-- D² ≤ number of occupied cells times number of ordered collisions. -/
theorem energy {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    (S.card:ℝ)^2 ≤ ((S.image f).card:ℝ) *
      ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ)^2 := by
  have eq : (S.card:ℝ) = ∑ b ∈ S.image f, ((S.filter fun a => f a = b).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f S
  rw [eq]
  simpa using sum_mul_sq_le_sq_mul_sq (S.image f) (fun _ => (1:ℝ))
    (fun b => ((S.filter fun a => f a = b).card : ℝ))

end Triple
#print axioms Triple.allowed
#print axioms Triple.sizes
#print axioms Triple.energy
