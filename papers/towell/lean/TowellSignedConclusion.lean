import TowellSignedLabels

/-! Translation by 2X preserves oddness and makes every shift nonnegative.
The new inputs are at most 3X. The loss is a constant in the error bound. -/
namespace TowellSigned
open TowellSignedStatement Finset Filter
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section

variable {P : Finset ℕ} {H : Finset ℤ} {h : ℤ} {b c N p t n X T : ℕ} {F : Score}

theorem signed_comparison : comparison := by
  intro ε ep
  obtain ⟨γ,gp,law⟩ := TowellStatement.result ε ep
  refine ⟨γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := law D dp
  obtain ⟨A,run⟩ := eventually_atTop.mp h
  refine ⟨C * (3:ℝ)^(28/43+ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A] with X ax
  intro H b N F size odd hi room ok
  suffices finite : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      |sample P H b N F - N * model P H F| ≤ C * (3:ℝ)^(28/43+ε) * (X:ℝ)^(28/43+ε) from
    ⟨finite,to_all room ok finite⟩
  intro P pr
  by_cases zero : N = 0
  · subst N
    simp only [sample,range_zero,sum_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    positivity
  have valid : allowed X b H := by simpa using room 0 (by omega)
  obtain ⟨big,lo⟩ := offset_space valid
  have ob := Nat.odd_iff.mp odd
  have shifted : Odd (b+2*X) := Nat.odd_iff.mpr (by omega)
  have v := run (3*X) (by omega) P (moved (2*X) H) (b+2*X) N (score (2*X) F)
    pr (moved_size gp dp size) shifted lo (by omega) (fun s => ok (restore (2*X) s))
  rw [transfer big,rotate_model big (fun p hp => (pr p hp).1),
    Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at v
  exact v

end
end TowellSigned

namespace TowellSignedStatement

theorem result : conclusion :=
  ⟨TowellSigned.complete_labels,TowellSigned.signed_limit,TowellSigned.signed_comparison⟩

#print axioms result

end TowellSignedStatement
