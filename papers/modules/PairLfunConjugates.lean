import PairLfunScore
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.Polynomial.RingDivision

/-! Compute the polynomial score by splitting a minimal polynomial
over its finite field of definition. -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}

lemma score_linear_prod {α : Type*} (c b : K) (I : Finset α) (x : α → K)
    (nz : ∀ i ∈ I, x i ≠ 0) :
    (∏ i ∈ I, (X-C (x i))).coeff 0 ≠ 0 ∧
    score c b (∏ i ∈ I, (X-C (x i))) = ∑ i ∈ I, (c*x i + b*((x i)⁻¹)^2) := by
  induction I using Finset.induction_on with
  | empty => simp [score_one]
  | @insert i I hi ih =>
    obtain ⟨p0,eq⟩ := ih (fun j hj => nz j (mem_insert_of_mem hj))
    have i0 : (X-C (x i)).coeff 0 ≠ 0 := by simp [coeff_sub,nz i (mem_insert_self ..)]
    have mon := monic_prod_of_monic I (fun j => X-C (x j)) (fun _ _ => monic_X_sub_C _)
    rw [prod_insert hi,sum_insert hi,mul_coeff_zero,score_mul (monic_X_sub_C _) mon i0 p0,
      score_linear,eq]
    exact ⟨mul_ne_zero i0 p0,rfl⟩

variable [Algebra F K] [Finite K]

lemma split_gen (pb : PowerBasis F K) :
    (minpoly F pb.gen).map (algebraMap F K) =
      ∏ e : K ≃ₐ[F] K, (X-C (e pb.gen)) := by
  have inj : Function.Injective (fun e : K ≃ₐ[F] K => e pb.gen) :=
    fun i j e => AlgEquiv.coe_toAlgHom_injective (pb.algHom_ext e)
  have mp := minpoly.monic pb.isIntegral_gen
  refine eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)) (mp.map _) ?_ ?_
  · refine Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) ?_
    intro e
    rw [dvd_iff_isRoot,IsRoot,eval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
  rw [mp.natDegree_map,pb.natDegree_minpoly,natDegree_prod _ _
    (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C,sum_const,card_univ,smul_eq_mul,mul_one,
    Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank,pb.finrank,le_refl]

lemma score_gen (pb : PowerBasis F K) (nz : pb.gen ≠ 0) (c b : F) :
    (minpoly F pb.gen).coeff 0 ≠ 0 ∧
    score c b (minpoly F pb.gen) =
      Algebra.trace F K (algebraMap F K c * pb.gen + algebraMap F K b * (pb.gen⁻¹)^2) := by
  obtain ⟨p0,eq⟩ := score_linear_prod (algebraMap F K c) (algebraMap F K b)
    univ (fun e : K ≃ₐ[F] K => e pb.gen) (fun e _ => (map_ne_zero_iff e e.injective).mpr nz)
  rw [← split_gen pb,coeff_map] at p0
  refine ⟨fun z => p0 (by rw [z,map_zero]),?_⟩
  apply (algebraMap F K).injective
  rw [← score_map,split_gen pb,eq,trace_eq_sum_automorphisms]
  simp only [map_add,map_mul,map_pow,map_inv₀,AlgEquiv.commutes]

#print axioms score_gen
end
end PairLfun
