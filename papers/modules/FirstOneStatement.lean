import FirstCurveStatement

/-! Leaving one power out. Count zero successes among the first N odd
inputs. Complete heights and the midpoints of heights attain the exact
lower and upper limiting proportions. -/
namespace FirstOneStatement
open Filter Real PrefixStatement FirstCurveStatement
open scoped Topology
noncomputable section

def conclusion : Prop :=
  let g := firstN (noOmission 0)
  let a := 1-8/π^2
  ∃ b : ℝ, b < a ∧
    Tendsto (fun h : ℕ => g (2^h)) atTop (𝓝 b) ∧
    Tendsto (fun h : ℕ => g (mid 1 h)) atTop (𝓝 ((2*b+a)/3)) ∧
    liminf g atTop = b ∧ limsup g atTop = (2*b+a)/3 ∧
    ∀ x, cluster g x ↔ b ≤ x ∧ x ≤ (2*b+a)/3

end
end FirstOneStatement
