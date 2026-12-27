import PackRadical

namespace Pack
open Finset Real Filter NumberField IsDedekindDomain MvPolynomial
open scoped Classical Topology
noncomputable section
variable {k n m d p : ℕ} {s : ℚ} {S : Finset ℕ}

lemma rank_one (L : IntermediateField ℚ ℚ) : Module.finrank ℚ L ≤ 1 := by
  have u := LinearMap.finrank_le_finrank_of_injective (f := L.val.toLinearMap)
    (fun _ _ h => Subtype.ext h)
  simpa using u

lemma nonzero (y : Fin (k+1) → ℚ) (sp : 0 < s)
    (good : ∀ i, supported S (y i/s)) (i : Fin (k+2)) : parts y s i ≠ 0 := by
  cases i using Fin.lastCases with
  | last => rw [bottom];exact neg_ne_zero.mpr sp.ne'
  | cast i =>
    rw [piece]
    exact fun z => (good i).pos.ne' (by rw [z,zero_div])

theorem from_sharp (src : Source.SharpHigherAbc) : ABC := by
  intro k kp ε ep
  obtain ⟨P,nz,_,_,sharp⟩ := src (k+1) (by omega) ε ep 1 le_rfl
  obtain ⟨C,bound⟩ := sharp 1 (by norm_num)
  refine ⟨P,nz,(1+ε)*Source.charge ℚ ℚ + C * Source.cost 1 ℚ,?_⟩
  intro y s S m d sp sum eval pr good dp cop eq
  have zero : (∑ i, parts y s i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [piece,bottom,sum,add_neg_cancel]
  have avoid : aeval (parts y s ∘ Fin.castSucc) P ≠ 0 := by
    rw [show parts y s ∘ Fin.castSucc = y from funext piece,aeval_eq_eval]
    exact eval
  have ineq := bound ℚ ℚ (parts y s) zero (nonzero y sp good) avoid (rank_one _)
  unfold Source.tupleHeight at ineq
  rw [Module.finrank_self,Nat.cast_one,div_one] at ineq
  have u := mul_le_mul_of_nonneg_left (primes sp pr good) (by positivity : 0 ≤ 1+ε)
  apply (size dp cop eq).trans
  linarith only [ineq,u]

#print axioms from_sharp
end
end Pack
