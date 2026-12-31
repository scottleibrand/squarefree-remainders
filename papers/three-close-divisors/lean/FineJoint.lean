import FineCount
namespace TripleCount.Endpoint
open Real Filter TripleBend Finset
open scoped Classical
noncomputable section

theorem polylogLower {v A : ℝ} (h : RootRate v) (ha : 1 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop,
      c * value v 0 x / (log (time x))^(20*(1-leadingCost v)) ≤ count A x := by
  obtain ⟨D,p⟩ := fineLower h ha
  refine ⟨exp (-D),exp_pos _,?_⟩
  filter_upwards [p,valueEq v 0,logsTop.eventually (eventually_gt_atTop 0)] with x k y l
  refine le_trans (le_of_eq ?_) k
  rw [y,rpow_def_of_pos l,← exp_add,← exp_sub]
  exact congrArg exp (by ring)

/-- One pair of bounds for both endpoint conventions throughout any fixed
compact interval of ratios. The exponents on log T are proof losses. -/
theorem fineUniform {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ x : ℝ in atTop, ∀ A ∈ Set.Icc a b,
      let F := value root 0 x
      let Lx := log (log (log x))
      c * F / Lx^(20*(1-leadingCost root)) ≤ ((strict A ⌊x⌋₊).card:ℝ) ∧
      ((strict A ⌊x⌋₊).card:ℝ) ≤ count A x ∧
      count A x ≤ C * Lx^14 * F := by
  obtain ⟨c,pc,l⟩ := polylogLower rootSpec (show 1 < b+1 by linarith)
  obtain ⟨C,pC,u⟩ := polylogUpper rootSpec ha
  refine ⟨c,C,pc,pC,?_⟩
  filter_upwards [l,u] with x lb ub
  intro A h
  have k := bracket A ⌊x⌋₊
  refine ⟨lb.trans ((fewer (add_le_add_left h.2 1) x).trans ?_),
    Nat.cast_le.mpr (card_le_card k.2),(fewer h.1 x).trans ?_⟩
  · exact Nat.cast_le.mpr (card_le_card k.1)
  · simpa only [value,sub_zero,time] using ub
end
end TripleCount.Endpoint
#print axioms TripleCount.Endpoint.polylogLower
#print axioms TripleCount.Endpoint.fineUniform
