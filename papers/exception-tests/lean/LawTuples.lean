import LawEuler

/-! Uniform squarefree tuple estimate with the true Euler product, even for growing sets of shifts. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
variable {ε : ℝ}

theorem tuples (ep : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (H : Finset ℕ) (b N : ℕ),
    (∀ a ∈ H, a^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
    (∀ a ∈ H, a < b) → b+N ≤ X+1 → N ≤ X →
      |(countAll H b N:ℝ) - N*main H| ≤ C*(X:ℝ)^(423/709+ε) := by
  obtain ⟨M,mp,γ,gp,ok⟩ := uniform ep
  refine ⟨M,mp,γ,gp,?_⟩
  intro D dp
  obtain ⟨C,cp,h⟩ := ok D dp
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro H b N cap size lo hi nx
  apply le_of_tendsto ((tendsto_const_nhds (x:=(countAll H b N:ℝ))).sub
    ((tendsto_const_nhds (x:=(N:ℝ))).mul (limit H))).abs
  filter_upwards [eventually_ge_atTop X] with T t
  have e := step (primes T) H b N blank (primes_ok T) cap size lo hi nx blank_ok
  rwa [blank_count (primes_ok T) (covers t) lo hi] at e

end
end PairBound.Law
