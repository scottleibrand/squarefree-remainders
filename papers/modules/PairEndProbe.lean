import ProbeBaseline
import ProbeRate
import PairWaiting

/-! The same waiting probabilities govern an interval against the
original rule and against the positive-power rule. The latter loses
at most a factor of two. This version uses the new error estimate. -/
namespace PairEnd.Probes
open Finset Filter Real Probe PairBound.Law.Far ShiftGap
open TowellAllStatement (pool)
open scoped Classical Topology
noncomputable section
variable {ε : ℝ}

lemma positive_only (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ L : ℕ, 1 ≤ L → 2^L ≤ X → X ≤ 2^(L+1) →
        |(((Ioc (2^L) X).filter miss).card:ℝ) - (X-2^L:ℕ)*Early.α L| ≤
          C*(X:ℝ)^(5/8+ε) := by
  obtain ⟨C,cp,h⟩ := PairWaiting.early ep
  refine ⟨C,cp,?_⟩
  filter_upwards [h] with X step
  intro L lp lx xl
  have e : (Ioc (2^L) X).filter miss = (Ioc 0 X).filter (Early.actual L) := by
    ext n
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨⟨lo,hi⟩,odd,f⟩
      refine ⟨⟨by omega,hi⟩,odd,?_⟩
      intro i valid
      have g : 2^(1+i) < n := (Nat.pow_le_pow_right (by decide) (show 1+i ≤ L by omega)).trans_lt lo
      exact ⟨g,f _ (by omega) g⟩
    rintro ⟨⟨_,hi⟩,bad⟩
    refine ⟨⟨PairBound.Law.Runs.must lp bad,hi⟩,bad.1,?_⟩
    intro i ip il
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (il.trans_le (hi.trans xl))
    have v := (bad.2 (i-1) (by omega)).2
    rwa [show 1+(i-1) = i by omega] at v
  rw [e]
  have tmp := step L lp lx
  rw [PairWaiting.run_count,PairWaiting.wait,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at tmp
  exact tmp

theorem base {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℕ in atTop,
      band (blocked (powers W)) W ≤ 2*band ExceptionQuestion.exceptional W +
        C*((2:ℝ)^W)^(5/8+ε) := by
  obtain ⟨C,cp,h⟩ := positive_only ep
  obtain ⟨D,dp,g⟩ := PairWaiting.from_left ep
  obtain ⟨K,go⟩ := eventually_atTop.mp (h.and g)
  refine ⟨(C+2*D)*(2:ℝ)^(5/8+ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K+2)] with W hw
  have grow : W+1 < 2^(W+1) := Nat.lt_two_pow_self
  have le : (2:ℕ)^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨first,second⟩ := go (2^(W+1)) (by omega)
  have a := (abs_le.mp (first W (by omega) le le_rfl)).2
  have b := (abs_le.mp (second W (by omega) le le_rfl)).1
  rw [← powers_band, Nat.cast_pow,Nat.cast_ofNat] at a
  rw [show PairWaiting.exceptions (2^W) (2^(W+1)) =
      band ExceptionQuestion.exceptional W from (Probe.all_band W).symm,
    show (PairWaiting.wait W+PairWaiting.wait (W+1))/4 =
      (Early.α W+Early.α (W+1))/2 by unfold PairWaiting.wait; ring, Nat.cast_pow,Nat.cast_ofNat] at b
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (2^(W+1)-2^W:ℕ))
    (ShiftGap.Early.positive (W+1)).le
  rw [mul_assoc (C+2*D),← Real.mul_rpow (by positivity) (by positivity),← pow_succ' (2:ℝ) W]
  linarith only [a,b,pos]

lemma governs_five (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, governs C (5/8+ε) X := by
  obtain ⟨γ,gp,h⟩ := PairInput.five_eighths ε ep
  obtain ⟨C,cp,step⟩ := h 1 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [step] with X law
  intro L lp top S v
  have x : L+1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) top
  have sz : (S.card:ℝ) ≤ 1*(Nat.log 2 X:ℝ)^γ := by
    rw [one_mul]
    have t : (1:ℝ) ≤ Nat.log 2 X := by exact_mod_cast (show 1 ≤ Nat.log 2 X by omega)
    exact (Nat.cast_le.mpr (v.1.trans ((Nat.le_succ L).trans x))).trans
      ((Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le t gp.le))
  have odd : Odd (2^L+1) := by simpa using odd_at lp 0
  have hi : 2^L+1+2*2^(L-1) ≤ X+2 := by rw [pow_succ] at top;have := times lp;omega
  have a := law (pool X) S (2^L+1) (2^(L-1)) (score (pool X) S)
    (fun _ m => (TowellComparison.pool_mem.mp m).2) sz odd
    (fun _ m => (v.2 _ m).1.trans_lt (by omega)) hi (by intro s;unfold score;split <;> norm_num)
  rw [sample_eq lp top v.2,Nat.cast_pow,Nat.cast_ofNat] at a
  exact a

#print axioms base
#print axioms governs_five
end
end PairEnd.Probes
