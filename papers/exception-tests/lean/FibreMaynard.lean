import FibreTransfer

/-! The precise external input used for primes. This is the dyadic part of Maynard, On the Brun–Titchmarsh theorem, Theorem 3, with the positive denominator cleared. All uses retain this hypothesis. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

def maynard : Prop := ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, 2 ≤ Q ∧ ∃ C : ℝ, 0 < C ∧
  ∀ L m a : ℕ, Q ≤ m → m^8 ≤ 2^L → 0 < a → a < m → a.Coprime m →
    (2:ℝ)^L ≤ C * (m:ℝ)^ε * m.totient * log ((2:ℝ)^L) * (drawn Nat.Prime (2^L) m a).card

/-- Lift any small modulus by a bounded power of two. The same residue remains reduced. -/
lemma lift_small (Q : ℕ) : ∀ᶠ L : ℕ in atTop, ∀ m a : ℕ, 36 ∣ m → 0 < m → m^8 ≤ 2^L →
    a.Coprime m → ∃ q : ℕ, m ∣ q ∧ Q ≤ q ∧ q ≤ 2^Q*m ∧ q^8 ≤ 2^L ∧ a.Coprime q := by
  filter_upwards [eventually_ge_atTop ((2^Q*Q)^8)] with L l
  intro m a d mp b co
  rcases le_total Q m with h|h
  · exact ⟨m,dvd_refl _,h,Nat.le_mul_of_pos_left _ (by positivity),b,co⟩
  have two := co.of_dvd_right (dvd_trans (by decide : 2 ∣ 36) d)
  have k : 2^Q*m ≤ 2^Q*Q := Nat.mul_le_mul_left _ h
  exact ⟨2^Q*m,dvd_mul_left ..,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ mp),
    le_rfl,(Nat.pow_le_pow_left k _).trans (l.trans Nat.lt_two_pow_self.le),
    (two.pow_right _).mul_right co⟩

lemma log_cost (ep : 0 < ε) (cp : 0 < C) :
    ∀ᶠ L : ℕ in atTop, C * log ((2:ℝ)^L) ≤ size L ε := by
  have big := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  filter_upwards [big.eventually ((isLittleO_log_rpow_atTop ep).bound
    (show 0 < C⁻¹ by positivity))] with L small
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (log_nonneg
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))),abs_of_nonneg (by positivity),← div_eq_inv_mul] at small
  exact (mul_comm ..).trans_le ((le_div_iff₀ cp).mp small)

lemma below (co : a.Coprime m) (d : 36 ∣ m) : 0 < a := by
  have u := co.of_dvd_right (dvd_trans (by decide : 2 ∣ 36) d)
  have h := Nat.odd_iff.mp (Nat.coprime_two_right.mp u)
  omega

lemma lift_count (S : ℕ → Prop) (d : m ∣ q) (X a : ℕ) :
    (drawn S X q a).card ≤ (drawn S X m a).card := by
  apply card_le_card
  intro n hn
  obtain ⟨rng,pr,h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨rng,pr,h.of_dvd d⟩

end
end ShiftGap.Price.Fibre
