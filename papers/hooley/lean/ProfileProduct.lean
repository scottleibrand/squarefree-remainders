import ProfileState

/-! The product using one fair choice for each distinct prime. -/
noncomputable section
open Finset Real DeltaLimit DeltaOrder
namespace DivisorProfile

def simple (x n : ℕ) (u : ℝ) := ∏ p ∈ n.primeFactors, bit u (ratio x p)

/-- Telescoping for complex numbers in the closed unit disc. -/
lemma prod_diff {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have i₁ := hf i (mem_insert_self i s)
    have f₁ := fun j hj => hf j (mem_insert_of_mem hj)
    have g₁ := fun j hj => hg j (mem_insert_of_mem hj)
    have g₂ : ‖∏ j ∈ s, g j‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) g₁
    rw [prod_insert hi,prod_insert hi,sum_insert hi,
      show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, g j) + f i*((∏ j ∈ s, f j) - ∏ j ∈ s, g j) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) g₂)
      ((mul_le_of_le_one_left (norm_nonneg _) i₁).trans (ih f₁ g₁))

lemma simple_unit (x n : ℕ) (u : ℝ) : ‖simple x n u‖ ≤ 1 := by
  unfold simple
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => bit_norm _ _)

lemma prime_phi {p : ℕ} (hp : p.Prime) (x : ℕ) (u : ℝ) :
    phi p (log x)⁻¹ u = bit u (ratio x p) := by
  have h := strip_prime hp one_ne_zero (Nat.coprime_one_right p) (log x)⁻¹ u
  have hi : phi 1 (log x)⁻¹ u = 1 := by simp [phi,tau,phase,wave]
  simpa only [mul_one,hi,one_mul,ratio,div_eq_mul_inv] using h

lemma all_phi {n : ℕ} (hn : 0 < n) (l u : ℝ) :
    phi n l u = ∏ p ∈ n.primeFactors, phi (p ^ n.factorization p) l u := by
  have hcop : (↑n.primeFactors : Set ℕ).Pairwise (Function.onFun Nat.Coprime
      (fun p => p ^ n.factorization p)) := by
    intro p hp q hq hne
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow_left _).pow_right _
  have ht := (transform_mult l u).map_prod _ _ hcop
  rw [← Nat.prod_primeFactors_pow_factorization hn.ne'] at ht
  have tc : tau n = ∏ p ∈ n.primeFactors, tau (p^n.factorization p) := by
    simp only [tau,Nat.card_divisors hn.ne',Nat.cast_prod]
    exact prod_congr rfl fun p hp => by
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp),card_map,card_range]
  simp only [phi,← transform_eq,prod_mul_distrib, ← Complex.ofReal_prod, prod_inv_distrib,
    ← tc,← ht]

lemma bit_cost (u r : ℝ) : ‖bit u r - 1‖ ≤ |2*π*u| * |r| := by
  rw [show bit u r - 1 = (phase (-r) u - 1)/2 by unfold bit; ring,
    norm_div,Complex.norm_ofNat]
  exact (half_le_self (norm_nonneg _)).trans (displacement u r)

private lemma repeat_cost {x p k : ℕ} (hx : 0 < log x) (hp : p.Prime)
    (hk : 1 ≤ k) (u : ℝ) :
    ‖phi (p^k) (log x)⁻¹ u - bit u (ratio x p)‖ ≤
      3*|2*π*u| * (((k:ℝ)-1)*ratio x p) := by
  rcases hk.eq_or_lt with e|e
  · rw [← e,pow_one, prime_phi hp]
    simp
  have h₂ : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k from e)
  have hr : 0 ≤ ratio x p := div_nonneg
    (log_nonneg (by exact_mod_cast hp.pos)) hx.le
  have a := rest (pow_ne_zero k hp.ne_zero) (inv_nonneg.mpr hx.le) u
  rw [Nat.cast_pow,log_pow,mul_assoc (k:ℝ) (log p),← div_eq_mul_inv] at a
  have b := bit_cost u (ratio x p)
  rw [abs_of_nonneg hr] at b
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
  rw [norm_sub_rev (1:ℂ)]
  refine (add_le_add a b).trans ?_
  change |2*π*u| * ((k:ℝ)*ratio x p) + _ ≤ _
  have h := mul_le_mul_of_nonneg_right (by linarith : (k:ℝ)+1 ≤ 3*((k:ℝ)-1))
    (mul_nonneg (abs_nonneg (2*π*u)) hr)
  linarith

theorem simple_error {x n : ℕ} (h : Valid x n) (u : ℝ) :
    ‖phi n (log x)⁻¹ u - simple x n u‖ ≤
      3*|2*π*u| * (1 - moment x n 0) := by
  rw [all_phi h.pos, simple]
  refine (prod_diff _ _ _ (fun _ _ => phi_unit _ _ _) (fun _ _ => bit_norm _ _)).trans ?_
  have e (p : ℕ) (hp : p ∈ n.primeFactors) :=
    repeat_cost h.large (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization h.pos.ne').mp
        (Nat.dvd_of_mem_primeFactors hp)) u
  refine (sum_le_sum e).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [sub_mul,one_mul,sum_sub_distrib,first_def]
  refine sub_le_sub ?_ le_rfl
  simp only [ratio,← mul_div_assoc,← sum_div,← split_log h.pos]
  exact (div_le_one h.large).mpr
    (log_le_log (by exact_mod_cast h.pos) (by exact_mod_cast h.le))

#print axioms simple_error
end DivisorProfile
