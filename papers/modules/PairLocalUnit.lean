import PairLocalPhase

/-! A unit first coordinate forces a unique second coordinate. -/
namespace PairLocal
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {t c d : ZMod p}

lemma shift_cancel {v : ZMod p} (nv : v ≠ 0) (t : ZMod p) :
    (t*(v⁻¹)^2)*v^2 = t := by
  rw [mul_assoc,← mul_pow,inv_mul_cancel₀ nv,one_pow,mul_one]

lemma shift_eq {v : ZMod p} (nv : v ≠ 0) (t j : ZMod p) :
    j*v^2 + t = 0 ↔ j = -(t*(v⁻¹)^2) := by
  rw [add_eq_zero_iff_eq_neg]
  constructor
  · intro e
    apply mul_right_cancel₀ (pow_ne_zero 2 nv)
    rw [neg_mul,shift_cancel nv,e]
  · intro e
    rw [e,neg_mul,shift_cancel nv]

lemma unit_eval (ψ : AddChar (ZMod p) ℂ) (t c d : ZMod p) :
    unitSum ψ t c d = phase ψ c (-d*t) := by
  unfold unitSum phase
  refine (sum_subset (erase_subset (0:ZMod p) univ) ?_).symm.trans ?_
  · intro v hv hv'
    have z : v = 0 := by simpa using hv'
    simp [z]
  apply sum_congr rfl
  intro v hv
  have nv := (mem_erase.mp hv).1
  simp only [nv,ne_eq,not_false_eq_true,true_and,shift_eq nv,sum_ite_eq',
    mem_univ,ite_true]
  congr 1
  ring

lemma unit_ok (w : weil) : unitBound := by
  intro p fact odd ψ pr t c d nz alt
  rw [unit_eval]
  exact phase_bound w odd pr (alt.imp_right (fun ne => mul_ne_zero (neg_ne_zero.mpr ne) nz))

#print axioms unit_ok
end
end PairLocal
