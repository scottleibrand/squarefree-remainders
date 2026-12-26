import PairSieveSupplyBase

/-! Uniform supply of auxiliary primes for the large V estimate. -/
namespace PairSieve
open Finset Filter Real
open scoped Classical
noncomputable section

private lemma log_slow {a : ℝ} (ap : 0 < a) :
    ∀ᶠ X : ℕ in atTop, 2*log (X:ℝ) ≤ (X:ℝ)^a := by
  have h := (isLittleO_log_rpow_atTop ap).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 1] with X e hx
  have high : (1:ℝ) ≤ X := by exact_mod_cast hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg high),
    abs_of_nonneg (rpow_nonneg (by positivity) _)] at e
  linarith

theorem supply {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (h : ℕ) (t : ℤ), 0 < h → h ≤ X → t ≠ 0 → t.natAbs ≤ X →
      ∃ P : Finset ℕ, (X:ℝ)^(1/20:ℝ) ≤ P.card*(X:ℝ)^ε ∧
        ∀ p ∈ P, Aux h p t ∧ (X:ℝ)^(1/20:ℝ) ≤ p ∧ (p:ℝ) ≤ 16*(X:ℝ)^(1/20:ℝ) := by
  have pos : (0:ℝ) < 1/20 := by norm_num
  have grow := (tendsto_rpow_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have slack := (tendsto_rpow_atTop ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually raw_supply,log_slow pos,log_slow ep,
    slack.eventually (eventually_ge_atTop (2*log 16))] with X all one two big
  intro h t hp hx nz tx
  obtain ⟨R,pr,fit,mass⟩ := all
  let n := h*t.natAbs
  let P := R.filter fun p => ¬p ∣ n
  have tp := Int.natAbs_pos.mpr nz
  have xp : 0 < X := hp.trans_le hx
  have up : log (n:ℝ) ≤ (X:ℝ)^(1/20:ℝ) := by
    have rh := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hx : (h:ℝ) ≤ X)
    have rt := log_le_log (Nat.cast_pos.mpr tp) (Nat.cast_le.mpr tx : (t.natAbs:ℝ) ≤ X)
    rw [show n = h*t.natAbs by rfl,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith
  have rem := (loss pr (show 0 < n from Nat.mul_pos hp tp)).trans up
  have m : 2*(X:ℝ)^(1/20:ℝ) ≤ ∑ p ∈ R, log (p:ℝ) := mass
  rw [← sum_filter_add_sum_filter_not R (fun p => p ∣ n)] at m
  refine ⟨P,?_,?_⟩
  · calc
      _ ≤ ∑ p ∈ P, log (p:ℝ) := by unfold P; linarith only [m,rem]
      _ ≤ ∑ _ ∈ P, (X:ℝ)^ε := by
        refine sum_le_sum fun p hp' => ?_
        have inc := (mem_filter.mp hp').1
        have e := log_le_log (Nat.cast_pos.mpr (pr _ inc).1.pos) (fit p inc).2
        change log (p:ℝ) ≤ log (16*(X:ℝ)^(1/20:ℝ)) at e
        rw [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at e
        change 2*log 16 ≤ (X:ℝ)^ε at big
        linarith only [e,big,two,show (0:ℝ) ≤ (X:ℝ)^ε by positivity]
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  intro p inP
  obtain ⟨inc,avoid⟩ := mem_filter.mp inP
  obtain ⟨prime,gt⟩ := pr _ inc
  refine ⟨⟨prime,gt,?_,?_⟩,(fit p inc).1.le,(fit p inc).2⟩
  · exact fun e => avoid (dvd_mul_of_dvd_left e _)
  exact fun e => avoid (dvd_mul_of_dvd_right e _)

#print axioms supply
end
end PairSieve
