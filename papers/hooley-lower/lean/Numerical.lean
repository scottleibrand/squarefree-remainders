import Conclusion
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

/-- Finite input supplied by the two exhaustive arithmetic implementations.
V and D give the combined contributions and loss ceilings, in trillionths. -/
structure Computation where
  V : ℕ → ℤ
  D : ℕ → ℤ
  total : (∑ i ∈ Finset.Ico 1 32768, V i) = 1123573627609 + 72475267456
  loss : (∑ i ∈ Finset.Ico 1 32768, D i) = 355803832413 + 7725671520
  data : ∀ i ∈ Finset.Ico 1 32768,
    Row (L 32768 i) (U 32768 i) (32768*((V i:ℝ)/10^12)) (32768*((D i:ℝ)/10^12))

def Computation.grid (c : Computation) : ProofGrid where
  n := 32768
  hn := by norm_num
  I := Finset.Ico 1 32768
  A := fun i => (c.V i:ℝ)/10^12
  B := fun i => (c.D i:ℝ)/10^12
  rows := c.data
  fits := by
    intro i hi
    obtain ⟨l,u⟩ := Finset.mem_Ico.mp hi
    constructor
    · apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 32768)
      exact_mod_cast l
    · unfold U
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<32768),one_mul]
      exact_mod_cast Nat.succ_le_of_lt u
  enough := by
    rw [← Finset.sum_div,← Int.cast_sum,c.total]
    norm_num [cap]
  contraction := by
    rw [← Finset.sum_div,← Int.cast_sum,c.loss]
    norm_num

theorem Computation.result (c : Computation) :
    ∃ b : ℝ, 0.425 < b ∧
    ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Set.Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * b)) :=
  c.grid.hooley

#print axioms Computation.result
end Peaks
