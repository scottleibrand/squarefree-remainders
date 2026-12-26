import PairTranslateLow
import PairTranslateBox
import PairTranslateParameters
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The same small and middle ranges work for every exponent
at least 5/8. The constant here does not depend on δ. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}
open Filter Real
variable {β : ℝ}

lemma central_bound (xs : (1:ℝ) ≤ X) (vp : 0 < V) (uv : V ≤ U) (b : 5/8 ≤ β)
    (big : 64 ≤ (X:ℝ)^(1/30:ℝ)) (top : (U:ℝ) ≤ (X:ℝ)^(1-β))
    (lo : (X:ℝ)^(7/24:ℝ) < V) (vm : (V:ℝ) ≤ (X:ℝ)^(β-3/10))
    (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2) :
    (S.card:ℝ) ≤ 512*(X:ℝ)^β := by
  have xp : (0:ℝ) < X := by linarith
  obtain ⟨Q,Z,maxZ,v4,qp,zp,short,gap,tiny,fits,cap⟩ := parameters xs vp uv b big top lo
  have raw := central valid v4 qp zp short gap tiny fits cap
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  calc
    _ ≤ 128^4*(V:ℝ)^4*Z^6 := by exact_mod_cast raw
    _ ≤ 128^4*((X:ℝ)^(β-3/10))^4*(2*(X:ℝ)^(1/5:ℝ))^6 := by gcongr
    _ = 128^4*2^6*((X:ℝ)^β)^4 := by
      rw [mul_pow 2, mul_mul_mul_comm _ _ (2^6),← rpow_mul_natCast xp.le,
        ← rpow_mul_natCast xp.le,← rpow_add xp,← rpow_mul_natCast xp.le]
      congr 2
      push_cast
      ring
    _ ≤ _ := by
      rw [mul_pow 512]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem small (b : 5/8 ≤ β) : PairBox.small β := by
  intro δ dp
  refine ⟨512,by norm_num,?_⟩
  have scale : ∀ᶠ X : ℕ in atTop, 64 ≤ (X:ℝ)^(1/30:ℝ) :=
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/30 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop _)
  filter_upwards [scale,eventually_ge_atTop 1] with X big xp
  intro U V vp uv prod top vm t _ _ S valid
  have xs : (1:ℝ) ≤ X := by exact_mod_cast xp
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le xs (le_add_of_nonneg_right dp.le)) (by norm_num))
  rcases le_or_gt (V:ℝ) ((X:ℝ)^(7/24:ℝ)) with lo|lo
  · exact (low_bound xs vp uv b big prod top lo valid).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  exact central_bound xs vp uv b big top lo vm valid

theorem combine (b : 5/8 ≤ β) (large : PairBox.large β) : PairBox.bound β := by
  intro δ dp
  obtain ⟨C,cp,a⟩ := small b δ dp
  obtain ⟨D,dpos,d⟩ := large δ dp
  refine ⟨C+D, by positivity, ?_⟩
  filter_upwards [a,d] with X low high
  intro U V vp uv prod top t nz tx S valid
  rcases le_or_gt (V:ℝ) ((X:ℝ)^(β-3/10)) with lo|lo
  · exact (low U V vp uv prod top lo t nz tx S valid).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dpos.le) (by positivity))
  exact (high U V vp uv prod top lo t nz tx S valid).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cp.le) (by positivity))

#print axioms small
#print axioms combine
end
end PairEnergy
