import Signs

/-! No finite menu of price ratios for any tree carrying a critical
flow. The input common to *all* trees is the comparison-price estimate
on finite nested tests. All schedule, derivative and budget properties
are consequences. -/
namespace Ties
open Finset
noncomputable section
variable {p μ : Word → ℝ} {d K lo hi : ℝ}

theorem critical_rates_infinite (H : Growth p) (X : LocalTests p)
    (G : Current p μ d lo hi) (pos : 0 < K) (C : ChainPrices d K) : ¬finiteRates p :=
  G.infinite H (X.pass H) (verified_slopes H X) pos (C.comparisons H (supports H))

theorem finite_type_impossible {α : Type} [Fintype α] (L : Presentation α p)
    (H : Growth p) (X : LocalTests p) (hd : 0 < d) (pos : 0 < K) (C : ChainPrices d K)
    (h : α → ℝ) (positive : ∀ i, 0 < h i) : ¬L.Eigen d h := by
  intro eq
  obtain ⟨_,_,_,G⟩ := L.current H hd h positive eq
  exact critical_rates_infinite H X G pos C L.finite

#print axioms critical_rates_infinite
#print axioms finite_type_impossible
end
end Ties
