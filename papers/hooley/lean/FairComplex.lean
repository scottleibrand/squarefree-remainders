import FairDensity

open MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace DeltaLimit.Fair

lemma phase_conj (y u : ℝ) : conj (phase y u) = phase y (-u) := by
  unfold phase wave
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  congr 1
  ring

theorem complex_formula {p : ℕ → ℝ} (hp : HasSum p 1) (y : ℝ) :
    (↑(invert (bits p) y) : ℂ) = ∫ u, phase y u * bits p u := by
  have sym (u : ℝ) : conj (bits p u) = bits p (-u) := by
    rw [← spectrum hp u,← spectrum hp (-u),← integral_conj]
    simp_rw [phase_conj]
  unfold invert
  apply Complex.conj_eq_iff_re.mp
  rw [← integral_conj]
  simp_rw [map_mul,phase_conj,sym]
  exact integral_neg_eq_self (fun u => phase y u * bits p u) volume

#print axioms complex_formula
end DeltaLimit.Fair
