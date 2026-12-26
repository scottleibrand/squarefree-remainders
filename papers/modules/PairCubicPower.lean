import PairCubicPowerRecurrence
import PairCubicPowerIsolate

/-! An eventual square-root bound on even indices controls every
reciprocal root, and hence the first power sum with sharp constant
three. No value of the implicit constant is required. -/
namespace PairLfun
open Finset Filter

theorem radius_even {ι : Type*} {s : Finset ι} {f : ι → ℂ} {p : ℝ}
    (pp : 0 < p)
    (h : Geometric p (fun n => ∑ i ∈ s, f i ^ (2*n))) :
    ‖∑ i ∈ s, f i‖ ≤ s.card * Real.sqrt p := by
  have g : Geometric p (fun n => ∑ i ∈ s, (f i ^ 2) ^ n) := by
    simpa only [pow_mul] using h
  have b (i) (m : i ∈ s) : ‖f i‖ ≤ Real.sqrt p := by
    have u := power_sum_bound (f:=fun i => f i ^ 2) pp g m
    rw [norm_pow] at u
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt pp.le]
  exact (norm_sum_le s f).trans ((sum_le_sum b).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem bound_of_recurrence {A S : ℕ → ℂ} {p : ℕ} (pp : 0 < p) (one : A 0 = 1)
    (cut : ∀ n, 4 ≤ n → A n = 0)
    (eqn : ∀ n : ℕ, 0 < n → (n:ℂ)*A n = ∑ d ∈ Icc 1 n, S d * A (n-d))
    (growth : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ‖S (2*r)‖ ≤ C*(p:ℝ)^r) :
    ‖S 1‖ ≤ 3 * Real.sqrt p := by
  obtain ⟨a,b,c,idn⟩ := power_identity one cut eqn
  let f : Fin 3 → ℂ := fun i => if i=0 then a else if i=1 then b else c
  have h (n : ℕ) (np : 0 < n) : S n = -(∑ i, f i ^ n) := by
    rw [idn n np, Fin.sum_univ_three]
    norm_num [f]
  obtain ⟨C,cp,g⟩ := growth
  have ev : Geometric (p:ℝ) (fun n => ∑ i, f i ^ (2*n)) := by
    refine ⟨C,cp,?_⟩
    filter_upwards [g,eventually_ge_atTop 1] with n b np
    rwa [h (2*n) (by omega),norm_neg] at b
  rw [h 1 (by decide),norm_neg]
  simpa only [pow_one,card_univ,Fintype.card_fin,Nat.cast_ofNat] using
    radius_even (by exact_mod_cast pp : 0 < (p:ℝ)) ev

#print axioms bound_of_recurrence
end PairLfun
