import PairLfunConjugates

/-! The marker of x over F is its minimal polynomial raised to the
relative degree over F(x). Its degree is the full extension degree,
and its score is the trace of c x + b/x². -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}
open IntermediateField Module
variable [Algebra F K] [Finite K]

def mark (F : Type*) [Field F] [Algebra F K] (x : K) :=
  (minpoly F x)^(finrank F⟮x⟯ K)

lemma mark_monic (F : Type*) [Field F] [Algebra F K] (x : K) :
    (mark F x).Monic :=
  (minpoly.monic (IsIntegral.of_finite F x)).pow _

lemma mark_degree (F : Type*) [Field F] [Algebra F K] (x : K) :
    (mark F x).natDegree = finrank F K := by
  rw [mark,natDegree_pow,← adjoin.finrank (IsIntegral.of_finite F x),
    mul_comm,finrank_mul_finrank]

lemma mark_zero (F : Type*) [Field F] [Algebra F K] :
    (mark F (0:K)).coeff 0 = 0 := by
  rw [mark,coeff_pow_zero,minpoly.zero,coeff_X_zero,
    zero_pow (finrank_pos (R:=F⟮(0:K)⟯) (M:=K)).ne']

lemma score_mark (c b : F) {x : K} (nz : x ≠ 0) :
    (mark F x).coeff 0 ≠ 0 ∧
    score c b (mark F x) =
      Algebra.trace F K (algebraMap F K c * x + algebraMap F K b * (x⁻¹)^2) := by
  have ix := IsIntegral.of_finite F x
  have ng : (adjoin.powerBasis ix).gen ≠ 0 := by
    intro h
    have e := congrArg (algebraMap F⟮x⟯ K) h
    rw [adjoin.powerBasis_gen,AdjoinSimple.algebraMap_gen,map_zero] at e
    exact nz e
  obtain ⟨p0,cost⟩ := score_gen (adjoin.powerBasis ix) ng c b
  rw [adjoin.powerBasis_gen,minpoly_gen] at p0 cost
  rw [mark,coeff_pow_zero,score_pow (minpoly.monic ix) p0, cost]
  refine ⟨pow_ne_zero _ p0,?_⟩
  let y : F⟮x⟯ := algebraMap F F⟮x⟯ c * AdjoinSimple.gen F x +
    algebraMap F F⟮x⟯ b * ((AdjoinSimple.gen F x)⁻¹)^2
  have e : algebraMap F⟮x⟯ K y =
      algebraMap F K c * x + algebraMap F K b * (x⁻¹)^2 := by
    unfold y
    rw [map_add,map_mul,map_mul,map_pow,map_inv₀,AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
  rw [← e,← Algebra.trace_trace (S:=F⟮x⟯) (T:=K),Algebra.trace_algebraMap,map_nsmul]

#print axioms score_mark
#print axioms mark_degree
end
end PairLfun
