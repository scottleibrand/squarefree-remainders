import BudgetStatement
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A power saving leaves room inside a progression with small modulus.
The modulus includes a factor of two to prescribe odd parity. The
extra unit in the count pays for rounding down the progression length. -/
namespace Budget.Force
open Filter Real Finset ShiftGap ExceptionQuestion RosterStatement
open scoped Classical
noncomputable section

lemma square_weight (P : Finset ℕ) : (modulus P:ℝ) = weight P ^ 2 := by
  rw [modulus,weight,prod_pow,Nat.cast_pow,Nat.cast_prod]

lemma room {E : ℕ → Prop} (save : saving (Probe.total E)) (r : ℕ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop,
      ∀ P : Finset ℕ, weight P ≤ ((2:ℝ)^h)^γ →
      (Probe.total E (2^(h+2)) + 1) * (2 * (modulus P:ℝ)) ≤ (2:ℝ)^(h-r-1) := by
  obtain ⟨α,lt,C,cp,bound⟩ := save
  let β := max α 0
  have bp : 0 ≤ β := le_max_right ..
  have bl : β < 1 := max_lt lt (by norm_num)
  let γ := (1-β)/4
  have gp : 0 < γ := by unfold γ;linarith
  let scale := β + (γ + γ)
  have gap : 0 < 1-scale := by unfold scale γ;linarith
  let K := C*(4:ℝ)^β + 1
  have kp : 0 < K := by unfold K;positivity
  have lim := (tendsto_rpow_atTop gap).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ)))
  refine ⟨γ,gp,?_⟩
  filter_upwards [eventually_ge_atTop (r+1),
    lim.eventually (eventually_ge_atTop (K*2*(2:ℝ)^(r+1)))] with h big high
  let x := (2:ℝ)^h
  have xp : 1 ≤ x := one_le_pow₀ (by norm_num)
  have x0 : 0 < x := zero_lt_one.trans_le xp
  change K*2*(2:ℝ)^(r+1) ≤ x^(1-scale) at high
  have upper : Probe.total E (2^(h+2)) + 1 ≤ K * x^β := by
    have u := bound (2^(h+2)) (one_le_pow₀ (by decide))
    rw [Nat.cast_pow,Nat.cast_ofNat,pow_add (2:ℝ),show (2:ℝ)^2=4 by norm_num] at u
    have t : (x*4)^α ≤ (x*4)^β :=
      rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..)
    rw [mul_rpow (z:=β) x0.le (by norm_num : (0:ℝ) ≤ 4)] at t
    change Probe.total E (2^(h+2)) ≤ C * (x*4)^α at u
    unfold K
    linarith only [u,mul_le_mul_of_nonneg_left t cp.le,one_le_rpow xp bp]
  intro P cheap
  have cost : 2 * (modulus P:ℝ) ≤ 2 * x^(γ+γ) := by
    rw [square_weight,rpow_add x0,← sq]
    have nn : 0 ≤ weight P := prod_nonneg fun _ _ => Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cheap 2) (by norm_num)
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^(r+1) by positivity)
  rw [← pow_add,show h-r-1+(r+1)=h by omega]
  calc
    _ ≤ (K * x^β) * (2 * x^(γ+γ)) * (2:ℝ)^(r+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul upper cost (by positivity) (by positivity))
        (by positivity)
    _ = (K*2*(2:ℝ)^(r+1)) * x^scale := by unfold scale;rw [rpow_add x0 β];ring
    _ ≤ x^(1-scale) * x^scale := mul_le_mul_of_nonneg_right high (by positivity)
    _ = _ := by rw [← rpow_add x0,sub_add_cancel,rpow_one]

#print axioms room

end
end Budget.Force
