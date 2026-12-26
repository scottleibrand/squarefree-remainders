import PairTau
import PairSieveAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! All divisor and harmonic factors are uniformly smaller than
any positive power of the sample scale. -/
namespace PairSieve
open Finset Filter Real
open scoped Classical
noncomputable section

variable {W : Finset ℕ} {t : ℤ} {h : ℕ} {D ε : ℝ}

theorem Good.loss (good : Good h W t) (hp : 0 < h) (cap : (h.divisors.card:ℝ) ≤ D) :
    (3:ℝ)^W.card*(core W).divisors.card ≤ D^3 := by
  have sub : W ⊆ h.primeFactors := fun p m =>
    Nat.mem_primeFactors.mpr ⟨(good p m).1,(good p m).2.2.1,hp.ne'⟩
  have d : 2^W.card ≤ h.divisors.card := by
    rw [Nat.card_divisors hp.ne']
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card sub)).trans
    rw [← prod_const]
    refine prod_le_prod fun p m => ?_
    obtain ⟨pr,dv,ne⟩ := Nat.mem_primeFactors.mp m
    exact Nat.succ_le_succ (pr.factorization_pos_of_dvd ne dv)
  have e : 3^W.card ≤ h.divisors.card^2 := by
    apply le_trans _ (Nat.pow_le_pow_left d 2)
    rw [← pow_mul,mul_comm W.card, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have c := card_le_card (Nat.divisors_subset_of_dvd hp.ne' (good.dvd hp))
  apply le_trans _ (pow_le_pow_left₀ (by positivity) cap 3)
  rw [pow_succ]
  exact_mod_cast Nat.mul_le_mul e c

theorem divisor_eventually (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ X^2 → (n.divisors.card:ℝ) ≤ (X:ℝ)^ε := by
  obtain ⟨m,gm⟩ := exists_nat_gt (3/ε)
  obtain ⟨C,b⟩ := PairBound.divisor_cost m
  have mp : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) gm)
  have room : 3 ≤ ε*m := by rw [mul_comm]; exact ((div_lt_iff₀ ep).mp gm).le
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 1] with X cx xp
  intro n np nx
  have ge : (1:ℝ) ≤ X := by exact_mod_cast xp
  have hi : n.divisors.card^m ≤ X^3 := (b n np.ne').trans
    ((Nat.mul_le_mul cx nx).trans_eq (by ring))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) mp.ne').mp
  rw [← rpow_mul_natCast (by positivity)]
  apply le_trans _ (rpow_le_rpow_of_exponent_le ge room)
  norm_num
  exact_mod_cast hi

theorem harmonic_eventually (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, 0 < H → H ≤ X → mass H ≤ (X:ℝ)^ε := by
  have l := (isLittleO_log_rpow_atTop ep).bound (show (0:ℝ)<1/2 by norm_num)
  have r := (tendsto_rpow_atTop ep).eventually (eventually_ge_atTop 2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l,
    tendsto_natCast_atTop_atTop.eventually r,eventually_ge_atTop 1] with X a b xp
  intro H hp hx
  have ge : (1:ℝ) ≤ X := by exact_mod_cast xp
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg ge),
    abs_of_nonneg (rpow_nonneg (by positivity) _)] at a
  have h := log_le_log (show 0 < (H:ℝ) by positivity) (Nat.cast_le.mpr hx)
  exact (mass_bound H).trans (by linarith)

end
end PairSieve
