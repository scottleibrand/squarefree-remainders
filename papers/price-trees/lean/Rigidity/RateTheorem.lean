import Rigidity.RatePower
import Rigidity.RestrictFinal
import Rigidity.RestrictThree

namespace Rigidity

theorem restrict_rule : restrictRule := fun _ _ => restriction_bound

theorem rate_theorem : ∃ z, limitingExponent z ∧ fixedRate z ∧ geometricChoice z := by
  obtain ⟨z,hz⟩ := exponent_finite restrict_rule threshold_three_lt_one
  exact ⟨z,hz,fixed_rate_of_restriction restrict_rule hz,geometric_choice hz⟩

theorem true_exponent : ∃ z : ℝ, (27/76:ℝ) ≤ z ∧
    zetaPlus = ↑z ∧ zetaMinus = ↑z ∧ endpointExponent = ↑z ∧
    ∀ x, rootEquation x → etaFGK x < z := by
  obtain ⟨z,⟨_,he,hp,hm,_⟩,_⟩ := rate_theorem
  have hl := EReal.coe_le_coe_iff.mp (zeta_lower.1.trans_eq hm)
  exact ⟨z,hl,hp,hm,he,fun _ hx => by linarith [eta_lt_354 hx]⟩

end Rigidity
