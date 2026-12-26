import ProbeBlocked
import ProbeSumBase
import FarErdos

/-! Omitting the test of n-1 costs at most a factor of two in the main
term. The two dyadic estimates use the same positive-exponent density. -/
namespace Probe
open Finset Filter
open scoped Classical
noncomputable section

lemma powers_band (W : ℕ) :
    band (blocked (powers W)) W =
    (((Ioc (2^W) (2^(W+1))).filter PairBound.Law.Far.miss).card:ℝ) := by
  unfold band
  congr 2
  ext n
  simp only [mem_filter,mem_Ioc]
  apply and_congr_right
  rintro ⟨lo,hi⟩
  constructor
  · rintro ⟨odd,bad⟩
    refine ⟨odd,fun e ep lt => ?_⟩
    have u := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (lt.trans_le hi)
    exact bad _ (mem_image.mpr ⟨e,mem_Ioc.mpr ⟨ep,by omega⟩,rfl⟩)
  rintro ⟨odd,bad⟩
  refine ⟨odd,fun h m => ?_⟩
  obtain ⟨e,he,rfl⟩ := mem_image.mp m
  obtain ⟨ep,ew⟩ := mem_Ioc.mp he
  exact bad e ep ((Nat.pow_le_pow_right (by decide) ew).trans_lt lo)

lemma all_band (W : ℕ) :
    band ExceptionQuestion.exceptional W =
    (((Ioc (2^W) (2^(W+1))).filter fun n => Odd n ∧
      ∀ e : ℕ, 2^e < n → ¬ Squarefree (n-2^e)).card:ℝ) := by
  unfold band
  congr 2
  ext n
  simp [ExceptionQuestion.exceptional]

theorem baseline {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ W : ℕ in atTop,
      band (blocked (powers W)) W ≤ 2*band ExceptionQuestion.exceptional W +
        C*((2:ℝ)^W)^(28/43+ε) := by
  obtain ⟨C,cp,h⟩ := PairBound.Law.Far.dyadic_failure ep
  obtain ⟨D,dp,g⟩ := PairBound.Law.Far.erdos_count ep
  obtain ⟨K,go⟩ := eventually_atTop.mp (h.and g)
  refine ⟨(C+2*D)*(2:ℝ)^(28/43+ε),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (K+2)] with W hw
  have grow : W+1 < 2^(W+1) := Nat.lt_two_pow_self
  have le : (2:ℕ)^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨first,second⟩ := go (2^(W+1)) (by omega)
  have a := (abs_le.mp (first W (by omega) le le_rfl)).2
  have b := (abs_le.mp (second W (by omega) le le_rfl)).1
  rw [← powers_band, Nat.cast_pow,Nat.cast_ofNat] at a
  rw [← all_band, Nat.cast_pow,Nat.cast_ofNat] at b
  have pos := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (2^(W+1)-2^W:ℕ))
    (ShiftGap.Early.positive (W+1)).le
  rw [mul_assoc (C+2*D),← Real.mul_rpow (by positivity) (by positivity),← pow_succ' (2:ℝ) W]
  linarith only [a,b,pos]

#print axioms baseline

end
end Probe
