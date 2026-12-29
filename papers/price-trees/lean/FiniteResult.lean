import EqualExponent
import Accuracy

/-! The statement on the scale of the original subset-sum exponent.
Every n gives a graph of prescribed shape with an explicit lower bound. -/
namespace Ties.Link
open Finset Real Rigidity
noncomputable section
variable {z d : ℝ}

def finiteExponents : Set ℝ := {x | ∃ d, Achievable d ∧ x = d/(1+d)}

theorem finite_lt (hz : limitingExponent z) {x : ℝ} (hx : x ∈ finiteExponents) : x < z := by
  obtain ⟨t,h,rfl⟩ := hx
  have u : 0 < 1-z := by linarith [price_half hz]
  have g := (lt_div_iff₀ u).mp (h.strict.trans_eq (exponent hz))
  rw [div_lt_iff₀ (by linarith [h.1])]
  linarith

theorem sharp (hz : limitingExponent z) : IsLUB finiteExponents z ∧ z ∉ finiteExponents := by
  refine ⟨⟨fun _ h => (finite_lt hz h).le,?_⟩,fun h => (finite_lt hz h).false⟩
  intro x upper
  by_contra! y
  have e : 0 < 1-z := by linarith [price_half hz]
  have f : 0 < 1-x := by linarith
  have g : z/(1-z) ≤ x/(1-x) := by
    apply (estimates hz).exact.1.2
    intro t h
    have b : Achievable t := h
    have a := upper (show t/(1+t) ∈ finiteExponents from ⟨t,h,rfl⟩)
    rw [le_div_iff₀ f]
    linarith [(div_le_iff₀ (by linarith [b.1] : 0 < 1+t)).mp a]
  linarith [(div_le_div_iff₀ e f).mp g]

theorem trial (hz : limitingExponent z) (n : ℕ) : ceilingTrial n blockExponent := by
  obtain ⟨x,h⟩ := spectral_no_strict
    (fun i x => (priceRatio_bounds i x).1) (fun i x => (priceRatio_bounds i x).2)
    hz.1 (by linarith [price_half hz]) (by norm_num) (price_limit_cost hz) n
  rw [power_sum,←exponent hz] at h
  exact ⟨_,of_box _,rfl,(agree _).mp x.property,h⟩

theorem fixed_shape (hz : limitingExponent z) (n : ℕ) :
    ∃ s, resetFloor n (z/(1-z)) ≤ s ∧ s/(1+s) < z ∧ LoopAt n s := by
  obtain ⟨s,u,_,h⟩ := accuracy (trial hz n)
  exact ⟨s,by rwa [←exponent hz],finite_lt hz ⟨s,h.achievable,rfl⟩,h⟩

theorem main_finite :
    ∃ z : ℝ, limitingExponent z ∧ IsLUB finiteExponents z ∧ z ∉ finiteExponents ∧
      ∀ n : ℕ, ∃ s, resetFloor n (z/(1-z)) ≤ s ∧ s/(1+s) < z ∧ LoopAt n s := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  exact ⟨z,hz,(sharp hz).1,(sharp hz).2,fixed_shape hz⟩

#print axioms Ties.Link.sharp
#print axioms Ties.Link.trial
#print axioms Ties.Link.fixed_shape
#print axioms Ties.Link.main_finite
end
end Ties.Link
