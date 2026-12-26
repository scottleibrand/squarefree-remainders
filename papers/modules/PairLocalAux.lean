import PairLocalUnit

/-! Auxiliary local factor. Translate j by t/v² at each nonzero v.
The twist is independent of v since v² is a square. -/
namespace PairLocal
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {t c d : ZMod p}

def row (ψ : AddChar (ZMod p) ℂ) (t c d v : ZMod p) :=
  ∑ j, (quadraticChar (ZMod p) (j*v^2+t) : ℂ) * ψ (c*v+d*j)

lemma row_zero (pr : ψ.IsPrimitive) (t c d : ZMod p) :
    row ψ t c d 0 = (quadraticChar (ZMod p) t : ℂ)*(if d = 0 then (p:ℂ) else 0) := by
  simp only [row,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,← mul_sum]
  by_cases dn : d = 0
  · simp [dn,ZMod.card]
  rw [linear_zero pr dn,ite_eq_right dn]

set_option maxHeartbeats 60000 in
lemma row_pos {v : ZMod p} (nv : v ≠ 0) (ψ : AddChar (ZMod p) ℂ) (t c d : ZMod p) :
    row ψ t c d v = ψ (c*v + (-d*t)*(v⁻¹)^2)*twisted ψ d := by
  rw [row,twisted,mul_sum]
  apply Fintype.sum_equiv (Equiv.addRight (t*(v⁻¹)^2))
  intro j
  have ch : quadraticChar (ZMod p) (j*v^2+t) =
      quadraticChar (ZMod p) (j+t*(v⁻¹)^2) := by
    rw [show j*v^2+t = (j+t*(v⁻¹)^2)*v^2 by rw [add_mul,shift_cancel nv],
      map_mul,quadraticChar_sq_one' nv,mul_one]
  have ph : c*v+d*j = c*v+(-d*t)*(v⁻¹)^2 + d*(j+t*(v⁻¹)^2) := by ring
  rw [ch,ph,AddChar.map_add_eq_mul]
  exact mul_left_comm _ _ _

lemma aux_eval (pr : ψ.IsPrimitive) (t c d : ZMod p) :
    aux ψ t c d = phase ψ c (-d*t)*twisted ψ d +
      (quadraticChar (ZMod p) t : ℂ)*(if d = 0 then (p:ℂ) else 0) := by
  change (∑ v, row ψ t c d v) = _
  rw [← sum_erase_add univ _ (mem_univ (0:ZMod p)),row_zero pr,phase,sum_mul]
  congr 1
  exact sum_congr rfl (fun v hv => row_pos (mem_erase.mp hv).1 ψ t c d)

lemma aux_ok (w : weil) : auxBound := by
  intro p fact odd ψ pr t c d nz
  rw [aux_eval pr]
  by_cases dn : d = 0
  · rw [dn,twist_zero odd,mul_zero,zero_add,ite_eq_left rfl,norm_mul,quad_norm nz,
      Complex.norm_natCast,one_mul]
    linarith [Nat.cast_nonneg (α:=ℝ) p]
  rw [ite_eq_right dn,mul_zero,add_zero,norm_mul,twist_norm odd pr dn]
  have b := phase_bound (c:=c) w odd pr (Or.inr (mul_ne_zero (neg_ne_zero.mpr dn) nz))
  refine (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg p)).trans ?_
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)]

theorem result (w : weil) : auxBound ∧ unitBound := ⟨aux_ok w,unit_ok w⟩

#print axioms aux_eval
#print axioms result
end
end PairLocal
