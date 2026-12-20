import LawSpill

/-! The absolute error allowance per residue class is 3 C / d^α.
This is enough for rounding below Y and for the expected size after T. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

structure Funds (k N T Y : ℕ) (C α : ℝ) : Prop where
  nn : 0 ≤ C
  round : ∀ d : ℕ, 0 < d → d ≤ Y → 1 ≤ C/(d:ℝ)^α
  tail : ∀ d : ℕ, T < d → (N:ℝ)/(d:ℝ)^k ≤ C/(d:ℝ)^α

def reserve (f : Masks) (P : Finset ℕ) (α : ℝ) :=
  ∏ p ∈ P, (1 + 2*((f p).card:ℝ)/(p:ℝ)^α)

def charge (f : Masks) (P : Finset ℕ) (d : ℕ) (C α : ℝ) :=
  3*(C/(d:ℝ)^α)*reserve f P α

def budget (k : ℕ) (f : Masks) (T Y : ℕ) (C α : ℝ) (A P : Finset ℕ) (b : ℕ) (S : Finset ℕ) :=
  charge f P (rad A) C α + spill k f T Y A P b S

lemma funding (cp : 0 ≤ C) : 3*(C/(rad A:ℝ)^α) + spill k f T Y A P b Q ≤
    budget k f T Y C α A P b Q := by
  apply add_le_add_left
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_prod₀ (fun p _ => le_add_of_nonneg_right (by positivity))

lemma cost_step (α C : ℝ) (d : ℕ) (f : Masks) (out : p ∉ P) :
    charge f (insert p P) d C α = charge f P d C α +
      ∑ _ ∈ f p, 2*charge f P (d*p) C α := by
  rw [sum_const,nsmul_eq_mul]
  unfold charge reserve
  rw [prod_insert out,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma budget_step (k b T Y : ℕ) (f : Masks) (S A : Finset ℕ) (C α : ℝ)
    (out : p ∉ P) (fresh : p ∉ A) :
    budget k f T Y C α A (insert p P) b S = budget k f T Y C α A P b S +
      ∑ t ∈ f p, 2*budget k f T Y C α (insert p A) P b (slice k p b t S) := by
  have e : rad (insert p A) = rad A*p := by rw [rad,prod_insert fresh,mul_comm];rfl
  unfold budget
  rw [cost_step _ _ _ _ out,spill_step _ _ _ _ _ _ _ out,e]
  simp only [mul_add,sum_add_distrib]
  ring

end
end PairBound.Law
