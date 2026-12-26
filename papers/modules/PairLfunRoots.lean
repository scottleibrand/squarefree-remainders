import PairLfunMarker

/-! Count the roots of one irreducible polynomial in any finite
extension with degree divisible by the degree of the polynomial.
The points correspond exactly to embeddings of F[T]/(P). -/
namespace PairLfun
open Finset Polynomial
open scoped Classical
noncomputable section
variable {F K : Type*} [Field F] [Field K] {P Q : F[X]} {c b : F}
open Module
variable [Algebra F K] [Fintype K]

lemma minpoly_count (mp : P.Monic) (ir : Irreducible P)
    (dv : P.natDegree ∣ finrank F K) :
    (univ.filter (fun x : K => minpoly F x = P)).card = P.natDegree := by
  let : Fact (Irreducible P) := ⟨ir⟩
  let pb := AdjoinRoot.powerBasis mp.ne_zero
  have gen : minpoly F pb.gen = P := AdjoinRoot.minpoly_powerBasis_gen_of_monic mp
  have dg : finrank F (AdjoinRoot P) = P.natDegree := pb.finrank
  have : Finite F := Finite.of_injective _ (algebraMap F K).injective
  have : Module.Finite F (AdjoinRoot P) := pb.finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  have dvd : finrank F (AdjoinRoot P) ∣ finrank F K := dg.symm ▸ dv
  symm
  calc
    _ = (univ : Finset (AdjoinRoot P →ₐ[F] K)).card := by
      rw [card_univ,FiniteField.card_algHom_of_finrank_dvd dvd,dg]
    _ = _ := by
      refine card_bij (fun u _ => u pb.gen) ?_ ?_ ?_
      · intro u _
        exact mem_filter.mpr ⟨mem_univ _,(minpoly.algHom_eq u u.injective pb.gen).trans gen⟩
      · exact fun _ _ _ _ eq => pb.algHom_ext eq
      intro x hx
      have root : aeval x (minpoly F pb.gen) = 0 := by
        rw [gen,← (mem_filter.mp hx).2,minpoly.aeval]
      exact ⟨pb.lift x root,mem_univ _,pb.lift_gen x root⟩

#print axioms minpoly_count
end
end PairLfun
