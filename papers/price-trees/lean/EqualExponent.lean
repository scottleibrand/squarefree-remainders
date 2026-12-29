import PriceEquivalence
import Endpoint
import Rigidity.PriceOptimum
import Rigidity.RateTheorem

/-! Identification with the equal subset sums problem. All quantities
on the probability side refer to the original Rigidity definitions. -/
namespace Ties.Link
open Finset Real Rigidity
open scoped Classical
noncomputable section
variable {z d : ℝ}

lemma power_sum (x : PriceSpace) (d : ℝ) (n : ℕ) :
    spectralPower priceChild priceRatio d n x = levelSum (priceAt x.val) n d := by
  have e (j : ℕ) : spectralWords j = nodes j := by
    ext u
    rw [spectralWords_mem,nodes_mem]
  have u (j : ℕ) :
      ∑ k ∈ range (j+1), spectralPower priceChild priceRatio d k x =
        ∑ k ∈ range (j+1), levelSum (priceAt x.val) k d := by
    rw [price_cumulative,e,level_total]
    rfl
  cases n with
  | zero => simpa using u 0
  | succ n =>
    have v := u (n+1)
    rw [sum_range_succ,sum_range_succ (f:=fun k => levelSum _ k d),u n] at v
    exact add_left_cancel v

theorem estimates (hz : limitingExponent z) : PowerEstimates (z/(1-z)) := by
  obtain ⟨a,b,u,v,h,k⟩ := price_bounds hz
  refine ⟨a,b,u,v,?_,?_⟩
  · intro n
    obtain ⟨x,m⟩ := h n
    rw [power_sum] at m
    exact ⟨_,of_box _,rfl,(agree _).mp x.property,m⟩
  intro n p H o X
  obtain ⟨x,rfl⟩ : p ∈ Set.range (fun x : PriceSpace => priceAt x.val) := by
    rw [exact_space]
    exact ⟨H,o,X⟩
  rw [←power_sum x]
  exact k n x

theorem exponent (hz : limitingExponent z) : blockExponent = z/(1-z) :=
  (estimates hz).identify

theorem infinite_prices (hz : limitingExponent z) (x : PriceSpace) (μ : Word → ℝ)
    (a b : ℝ) (C : Current (priceAt x.val) μ (z/(1-z)) a b) :
    ¬finiteRates (priceAt x.val) := by
  intro h
  exact (finite_gap (of_box _) ((agree _).mp x.property) C h).ne (exponent hz).symm

theorem no_eigen (hz : limitingExponent z) (x : PriceSpace)
    {α : Type} [Fintype α] (L : Presentation α (priceAt x.val))
    (h : α → ℝ) (m : ∀ a, 0 < h a) : ¬L.Eigen (z/(1-z)) h := by
  intro e
  have zpos : 0 < z/(1-z) := (exponent hz) ▸ benchmark_pos
  exact (estimates hz).exact.2 ⟨zpos,α,inferInstance,_,L,
    of_box _,(agree _).mp x.property,h,m,e⟩

theorem finite_answer :
    ∃ z : ℝ, limitingExponent z ∧ z < 1 ∧ blockExponent = z/(1-z) ∧
      IsLUB {s | Achievable s} (z/(1-z)) ∧ ¬Achievable (z/(1-z)) := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  exact ⟨z,hz,by linarith [price_half hz],exponent hz,(estimates hz).exact⟩

#print axioms Ties.Link.power_sum
#print axioms Ties.Link.estimates
#print axioms Ties.Link.exponent
#print axioms Ties.Link.infinite_prices
#print axioms Ties.Link.no_eigen
#print axioms Ties.Link.finite_answer
end
end Ties.Link
