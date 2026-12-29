import FiniteUpper
import FiniteLower
import DeltaPair
import TauTotal

/-! Unconditional fixed-width order for the squared Hooley function. -/
open DeltaLimit Finset
noncomputable section
namespace DeltaOrder

theorem quadraticOrder {w : ℝ} (hw : 0 < w) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : ℕ, 2 ≤ x →
      a * ((x:ℝ)*Real.log x) ≤ ∑ n ∈ Icc 1 x, delta n w ^ 2 ∧
      (∑ n ∈ Icc 1 x, delta n w ^ 2) ≤ b * ((x:ℝ)*Real.log x) := by
  obtain ⟨a,ha,hl⟩ := finiteLower total_lower hw
  obtain ⟨b,hb,hu⟩ := finiteUpper rawPair hw
  refine ⟨a,b,ha,hb, fun x hx => ?_⟩
  have h := Real.log_pos (show 1 < (x:ℝ) by exact_mod_cast hx)
  simpa only [target,one_mul] using And.intro (hl x h) (hu x h)

/-- Unit log width, including its right endpoint, with natural logarithms.
The constants are independent of the cutoff. -/
theorem hooley :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : ℕ, 2 ≤ x →
      (∑ n ∈ Icc 1 x,
        (⨆ u : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc u (u+1)).card : ℝ))^2) ∈
        Set.Icc (a * ((x:ℝ)*Real.log x)) (b * ((x:ℝ)*Real.log x)) :=
  quadraticOrder (w := 1) zero_lt_one

#print axioms quadraticOrder
#print axioms hooley
end DeltaOrder
