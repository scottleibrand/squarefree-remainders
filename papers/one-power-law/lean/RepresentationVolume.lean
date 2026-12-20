import RepresentationCRT

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

lemma product_count (S : Finset ℕ) (n : ℕ) (h : ∀ q ∈ S, Nat.Prime q) :
    ∀ (M : ℕ) [NeZero M], M = ∏ q ∈ S, q^2 →
    volume M S n = ∏ q ∈ S, ((q:ℝ)^2-1) := by
  induction S using Finset.induction_on with
  | empty =>
    intro M _ eq
    rw [prod_empty] at eq
    subst M
    simp [volume,within,flag]
  | @insert p S out ih =>
    intro M _ eq
    have hp := h p (mem_insert_self ..)
    have hs : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let V := ∏ q ∈ S, q^2
    have vp : 0 < V := prod_pos fun q hq => pow_pos (hs q hq).pos _
    let _ : NeZero V := ⟨vp.ne'⟩
    have cop : (p^2).Coprime V := by
      apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro q hq
      have diff : p ≠ q := fun e => out (e ▸ hq)
      exact ((Nat.coprime_primes hp (hs q hq)).mpr diff).pow_right _
    have dv (q) (hq : q ∈ S) : q^2 ∣ V := dvd_prod_of_mem _ hq
    rw [prod_insert out] at eq
    change M = p^2*V at eq
    subst M
    rw [crt_step n dv cop,prod_insert out,ih hs V rfl]

instance mod_ne_zero (B : ℕ) : NeZero (modulus B) := ⟨(modulus_pos B).ne'⟩

theorem expectation (B n : ℕ) :
    volume (modulus B) (primes B) n / (modulus B:ℝ) = expected B := by
  rw [product_count (primes B) n (fun _ h => (prime_mem.mp h).1.1) (modulus B) rfl]
  unfold modulus expected
  rw [Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have := (prime_mem.mp hp).1.1.pos
  rw [Nat.cast_pow]
  field_simp

end
end Representation
