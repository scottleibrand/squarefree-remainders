import TowellInterval

/-! The uniform comparison on all integers gives the odd-input law with
the same exponent. The number of observed primes never enters the bound. -/
namespace TowellStatement
open TowellComparison Finset PairBound.Law PairBound.Correlation Filter
open scoped Classical
noncomputable section

theorem result : conclusion := by
  intro ε ep
  obtain ⟨γ,gp,law⟩ := Far.uniform ep
  refine ⟨γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := law (D+2) (by positivity)
  refine ⟨C+4,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with X step xp
  intro P H b N F primes size odd lo hi ok
  have pr : Primes P := fun p hp => (primes p hp).1
  have absent : 2 ∉ P := fun m => (primes 2 m).2.false
  have x1 : 1 ≤ (X:ℝ)^(28/43+ε) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
  have c0 : 0 ≤ C*(X:ℝ)^(28/43+ε) := by positivity
  cases N with
  | zero =>
    simp only [sample,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    positivity
  | succ N =>
    apply (discard pr ok H b N).trans
    cases N with
    | zero =>
      simp only [sample,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
      rw [add_mul]
      linarith
    | succ N =>
      apply (add_le_add (discard pr ok H (b+2) N) le_rfl).trans
      have cut := padded_shifts lo
      have v := step (insert 2 P) (probes H) (b+3) (2*N) (test P H F) (padded_primes pr)
        (fun a ha => by rw [pow_one];have := cut a ha;omega) (pad_bound H gp xp size)
        cut (by omega) (by omega) (test_bound _ _ ok)
      rw [pairs P H F odd N,parity_model absent (Subset.refl _) pr H F,
        show (↑(2*N:ℕ):ℝ) * (model P H F / 2) = N * model P H F by push_cast;ring] at v
      apply (add_le_add (add_le_add v le_rfl) le_rfl).trans
      rw [add_mul]
      linarith

#print axioms result

end
end TowellStatement
