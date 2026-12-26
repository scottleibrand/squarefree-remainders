import RangeStatement

/-! A fixed number chosen and a fixed number omitted both produce
positive proportions with a non-vanishing downward bias. No exceptional
set with the claimed power saving can contain either set. -/
namespace BufferStatement
open Finset PowerStatement JointStatement RangeStatement Real
open scoped Classical
noncomputable section

def gap (r : ℕ) : ℝ := (8/π^2) * (if Even r then 2 else 1) / (8*2^r)

def below (f : ℕ → ℕ) (η : ℝ) (n : ℕ) :=
  Odd n ∧ 0 < D (f (H n)) n ∧ fraction (f (H n)) n + η < 8/π^2

/-- At least a fixed proportion 2^(-d) in every dyadic block from d on. -/
def often (f : ℕ → ℕ) (η : ℝ) :=
  ∃ d : ℕ, ∀ m : ℕ, 2^m ≤
    ((Ico (2^(m+d)) (2^(m+d+1))).filter (below f η)).card

def both : Prop :=
  ∀ r : ℕ, 0 < r → ∀ η : ℝ, η < gap r →
    often (fun _ => r) η ∧ often (fun h => h-(r+1)) η

def required : Prop :=
  ∀ K J : ℕ, 0 < K → 1 < J → ∀ η : ℝ,
    few (miss (fun _ _ => 8/π^2) K J η) → gap K ≤ η ∧ gap (J-1) ≤ η

/-- Even a model with uniform convergence to the constant at large k
cannot allow a fixed upper buffer as accuracy tends to zero. -/
def upper : Prop :=
  ∀ F : ℕ → ℕ → ℝ,
    (∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ k ≥ L, ∀ n : ℕ, 0 < n → |F k n - 8/π^2| ≤ ε) →
    ∀ K J : ℕ, 1 < J → ∀ η : ℝ, few (miss F K J η) → gap (J-1) ≤ η

def conclusion : Prop := both ∧ required ∧ upper ∧ RangeStatement.interior
end
end BufferStatement
