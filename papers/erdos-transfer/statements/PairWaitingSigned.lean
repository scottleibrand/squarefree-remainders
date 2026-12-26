import TowellSignedLabels
import PairFiveConclusion

/-! Translation by 2X preserves oddness and makes every shift nonnegative.
The new inputs are at most 3X. The loss is a constant in the error bound. -/
namespace PairWaiting
open TowellSigned
open TowellSignedStatement Finset Filter
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section

def signed (β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : Finset ℤ) (b N : ℕ) (F : Score), (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
      Odd b → b+2*N ≤ X+2 → (∀ i < N, allowed X (b+2*i) H) → (∀ s, |F s| ≤ 1) →
      (∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
        |sample P H b N F - N * model P H F| ≤ C*(X:ℝ)^(β+ε)) ∧
      |sample (pool X) H b N F - N * expectation H F| ≤ C*(X:ℝ)^(β+ε)

theorem move {β : ℝ} (law₀ : PairInput.Labelled β) : signed β := by
  intro ε ep
  obtain ⟨γ,gp,law⟩ := law₀ ε ep
  refine ⟨γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := law D dp
  obtain ⟨A,run⟩ := eventually_atTop.mp h
  refine ⟨C * (3:ℝ)^(β+ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A] with X ax
  intro H b N F size odd hi room ok
  suffices finite : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      |sample P H b N F - N * model P H F| ≤ C * (3:ℝ)^(β+ε) * (X:ℝ)^(β+ε) from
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

theorem signed_result : TowellSignedStatement.complete ∧ TowellSignedStatement.limits ∧
    signed (5/8) :=
  ⟨complete_labels,signed_limit,move PairInput.five_eighths⟩

#print axioms signed_result
end
end PairWaiting
