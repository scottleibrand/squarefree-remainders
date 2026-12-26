import PairLocalGauss

/-! A zero coefficient is handled by orthogonality or by counting
square roots. Only the genuine two-pole case uses the Weil input. -/
namespace PairLocal
open Finset
open scoped Classical
noncomputable section
variable {p : ℕ} [Fact p.Prime] {ψ : AddChar (ZMod p) ℂ} {t c d : ZMod p}
variable {b : ZMod p}

lemma quadratic_sum (odd : 2 < p) (pr : ψ.IsPrimitive) (nz : b ≠ 0) :
    (∑ v : ZMod p, ψ (b*(v⁻¹)^2)) = twisted ψ b := by
  have fibre (y : ZMod p) :
      (∑ x : ZMod p with x^2 = y, ψ (b*x^2)) =
      ((quadraticChar (ZMod p) y : ℂ)+1)*ψ (b*y) := by
    rw [sum_congr rfl (g:=fun _ => ψ (b*y)) (fun x hx => by rw [(mem_filter.mp hx).2]),
      sum_const,nsmul_eq_mul]
    have e := quadraticChar_card_sqrts (odd_char odd) y
    rw [Set.toFinset_ofPred] at e
    congr 1
    exact_mod_cast e
  have swap : (∑ v : ZMod p, ψ (b*(v⁻¹)^2)) = ∑ x : ZMod p, ψ (b*x^2) :=
    Fintype.sum_bijective Inv.inv inv_bijective _ _ (fun x => rfl)
  have sub : ∀ x ∈ (univ : Finset (ZMod p)), x^2 ∈ univ := fun _ _ => mem_univ _
  rw [swap,← sum_fiberwise_of_maps_to sub]
  simp_rw [fibre,add_mul,one_mul]
  rw [sum_add_distrib,linear_zero pr nz,add_zero]
  rfl

lemma phase_full (ψ : AddChar (ZMod p) ℂ) (c b : ZMod p) :
    phase ψ c b = (∑ v, ψ (c*v+b*(v⁻¹)^2))-1 := by
  rw [phase,eq_sub_iff_add_eq]
  have e := sum_erase_add univ (fun v : ZMod p => ψ (c*v + b*(v⁻¹)^2)) (mem_univ 0)
  simpa only [mul_zero,inv_zero,zero_pow (by decide : 2 ≠ 0),add_zero,
    AddChar.map_zero_eq_one] using e

lemma phase_bound (w : weil) (odd : 2 < p) (pr : ψ.IsPrimitive) (nz : c ≠ 0 ∨ b ≠ 0) :
    ‖phase ψ c b‖ ≤ 3*Real.sqrt p := by
  have base : 1 ≤ Real.sqrt (p : ℝ) := by
    have p1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    simpa using Real.sqrt_le_sqrt p1
  by_cases bc : b = 0
  · have nc := nz.resolve_right (not_not.mpr bc)
    rw [bc,phase_full]
    simp only [zero_mul,add_zero,linear_zero pr nc,zero_sub,norm_neg,norm_one]
    linarith
  by_cases cc : c = 0
  · rw [cc,phase_full]
    simp only [zero_mul,zero_add,quadratic_sum odd pr bc]
    refine (norm_sub_le ..).trans ?_
    rw [twist_norm odd pr bc,norm_one]
    linarith
  exact w odd ψ pr c b cc bc

#print axioms quadratic_sum
#print axioms phase_bound
end
end PairLocal
