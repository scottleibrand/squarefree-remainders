import EarlyCost

/-! Loss of log density in terms of the number of prime witnesses.
The factorial gain uses L^r / r! ≤ exp L uniformly, even when r = 0. -/
namespace ShiftGap.Early
open Finset Real Filter
open scoped Classical Topology
noncomputable section
variable {s t : Finset ℕ} {L R B : ℕ}

lemma min_small (L : ℕ) : minimum L ≤ L := by
  have a := min_le (s:=∅) (by simp [Envelope.Good]) 0 L
  rw [card_empty,zero_add] at a
  exact a.trans (Envelope.count_le ..)

lemma min_positive (p : 0 < L) : 0 < minimum L := by
  obtain ⟨s,_,e,_,h⟩ := min_spec L
  obtain ⟨q,hq,_⟩ := h 0 p
  rw [← e]
  exact card_pos.mpr ⟨q,hq⟩

lemma by_minimum (L : ℕ) : required L (minimum L) :=
  force_R (fun s hs n h => Nat.find_min' (feasible_some L) ⟨s,hs,rfl,n,h⟩)

lemma price_log (rp : 0 < R) :
    log (price R) = log 2 + R*(log 2 + 2 - log R) := by
  rw [price,log_mul (by norm_num) (by positivity),log_pow,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp]

lemma compare_log (lp : 0 < L) (rp : 0 < R) :
    (R:ℝ)*log L ≤ R*log R + (L:ℝ) := by
  have a := log_le_self (by positivity : 0 ≤ (L:ℝ)/R)
  rw [log_div (by positivity) (by positivity),le_div_iff₀ (by positivity)] at a
  linarith

theorem loss_lower (lp : 0 < L) :
    (minimum L:ℝ)*log L - 7*(L:ℝ) ≤ -log (α L) := by
  have m := min_positive lp
  have h := log_le_log (positive L) (upper (by_minimum L) m)
  rw [price_log m] at h
  have c := log_le_self (by norm_num : (0:ℝ) ≤ 2)
  have a := mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) (minimum L))
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast lp
  have b : (minimum L:ℝ) ≤ L := by exact_mod_cast min_small L
  linarith [compare_log lp m]

lemma factorial_log (lp : 0 < L) (R : ℕ) :
    (R:ℝ)*log L - L ≤ log R.factorial := by
  have pos : 0 < R.factorial := Nat.factorial_pos R
  have a := log_le_log (by positivity) (pow_div_factorial_le_exp (L:ℝ) (by positivity) R)
  rw [log_div (by positivity) (by positivity),log_exp,log_pow] at a
  linarith

lemma sample_log (hs : Envelope.Good s) (ht : Envelope.Good t)
    (dis : Disjoint s t) (cap : ∀ q ∈ t, q ≤ B) (bp : 0 < B) {a : ℕ}
    (ap : 0 < a) (cnt : a ≤ (sample L (s ∪ t)).card) :
    -log (α L) ≤ log (D s) + 2 * t.card * log B - log a := by
  have den := D_pos hs
  have h := log_le_log (by positivity) (bound_below hs ht dis cap cnt)
  rw [log_mul (positive L).ne' (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith

def kappa : ℝ := if 0 < Envelope.θ then 1 else 2

lemma kappa_pos : 0 < kappa := by unfold kappa;split <;> norm_num

lemma kappa_mul : kappa*Envelope.θ = Envelope.θ := by
  unfold kappa;split
  · exact one_mul _
  linarith [Envelope.nonneg]

lemma log_filling {m : ℕ} (hs : Envelope.Good s) (ht : Envelope.Good t)
    (dis : Disjoint s t) (eq : t.card = (vacancies L m s).card)
    (cap : ∀ q ∈ t, q ≤ B) (long : 0 < Envelope.θ → ∀ q ∈ t, L < period q)
    (lp : 0 < L) (bp : 0 < B) :
    -log (α L) ≤ log (D s) + 2 * t.card * log B - (2-kappa) * t.card * log L + L := by
  by_cases pos : 0 < Envelope.θ
  · have h := sample_log hs ht dis cap bp (Nat.factorial_pos _) (factorial hs ht dis eq (long pos))
    rw [kappa,ite_eq_left pos]
    linarith [factorial_log lp t.card]
  have h := sample_log hs ht dis cap bp (by decide : 0 < (1:ℕ)) (at_least_one hs ht dis eq)
  rw [Nat.cast_one,log_one] at h
  rw [kappa,ite_eq_right pos]
  linarith [Nat.cast_nonneg (α:=ℝ) L]

end
end ShiftGap.Early
