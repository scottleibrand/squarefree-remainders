import FarUniform

/-! Include the last legal exponent in the model comparison. Only positive remainders contribute to the main term. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L : ℕ} {ε : ℝ}

theorem limit (lp : 1 ≤ L) : Tendsto (forecast L) atTop (𝓝 (Early.α L)) := by
  obtain ⟨M,_,C,_,h⟩ := Runs.estimate (show (0:ℝ) < 1/10 by norm_num)
  exact forecast_limit h (by norm_num) lp

theorem runs (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ L : ℕ, 1 ≤ L → 2^L ≤ X →
        |(Branch.count X (actual L):ℝ) - (X-2^L:ℕ)*Early.α L| ≤ C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨γ,gp,good⟩ := uniform ep
  obtain ⟨C,cp,h⟩ := good 3 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro L lp lx
  apply le_of_tendsto ((tendsto_const_nhds (x:=(Branch.count X (actual L):ℝ))).sub
    ((tendsto_const_nhds (x:=((X-2^L:ℕ):ℝ))).mul (limit lp))).abs
  filter_upwards [eventually_ge_atTop X] with T xt
  have e := step (primes T) (cuts L) (2^L+1) (X-2^L) (score L) (primes_ok T)
    (fun a ha => by rw [pow_one];exact (legal lp ha).trans lx)
    (size gp.le lp lx) (fun a ha => Nat.lt_succ_of_le (legal lp ha))
    (by omega) (Nat.sub_le ..) (score_ok L)
  rw [← actual_sum lp lx xt] at e
  exact e

def miss (n : ℕ) := Odd n ∧ Fails n

theorem dyadic_failure (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ L : ℕ, 1 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
        |(((Ioc (2^L) X).filter miss).card:ℝ) - (X-2^L:ℕ)*Early.α L| ≤
          C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨C,cp,h⟩ := runs ep
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro L lp lx xl
  have e : (Ioc (2^L) X).filter miss = (Ioc 0 X).filter (actual L) := by
    ext n
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨lo,hi⟩,odd,f⟩
      refine ⟨⟨by omega,hi⟩,odd,?_⟩
      intro i valid
      have g : 2^(1+i) < n := (Nat.pow_le_pow_right (by decide) (show 1+i ≤ L by omega)).trans_lt lo
      exact ⟨g,f _ (by omega) g⟩
    rintro ⟨⟨_,hi⟩,bad⟩
    refine ⟨⟨must lp bad,hi⟩,bad.1,?_⟩
    intro i ip il
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (il.trans_le (hi.trans xl))
    have v := (bad.2 (i-1) (by omega)).2
    rwa [show 1+(i-1) = i by omega] at v
  rw [e]
  exact step L lp lx

end
end PairBound.Law.Far
