import CoreFill

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Branch Early
open scoped Classical Topology
noncomputable section
variable {s t v : Finset ℕ} {n L q y : ℕ} {δ : ℝ}

def cutoff (L : ℕ) := 4*(height L)^2
def net (L n : ℕ) (s : Finset ℕ) :=
  bill (s.filter (fun q => cutoff L < q)) + Envelope.count s n L * log L

lemma negligible (dp : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ((cutoff L:ℝ))^2 ≤ δ*L := by
  let k := min (δ/256) 1
  have kp : 0 < k := by unfold k; positivity
  have kl : k ≤ 1 := min_le_right ..
  have kd : k ≤ δ/256 := min_le_left ..
  have w := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).bound kp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually w,
    log_grows.eventually (eventually_ge_atTop 9),eventually_gt_atTop 0] with L h g lp
  have non := log_natCast_nonneg L
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg non, abs_of_nonneg
    (rpow_nonneg (by positivity : 0 ≤ (L:ℝ)) _)] at h
  have cap : (height L:ℝ) ≤ 2*(log L)^2 := by
    have a := Nat.ceil_lt_add_one (by positivity : 0 ≤ (log L)^2)
    unfold height
    push_cast
    nlinarith
  have kk : k^8 ≤ k := pow_le_of_le_one kp.le kl (by decide)
  calc
    _ ≤ (4*(2*(log L)^2)^2)^2 := by unfold cutoff;push_cast;gcongr
    _ = 256 * (log L)^8 := by ring
    _ ≤ 256*(k*((L:ℝ)^(1/8:ℝ)))^8 := by gcongr
    _ = 256*k^8*L := by
      rw [mul_pow,← Real.rpow_mul_natCast (by positivity : 0 ≤ (L:ℝ))]
      norm_num
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma discount (L n : ℕ) (s : Finset ℕ) (hs : Envelope.Good s) :
    net L n s ≤ quote L n s ∧ quote L n s ≤ net L n s + (cutoff L:ℝ)^2 := by
  let t := s.filter (fun q => cutoff L < q)
  have e := add_bill (show t ⊆ s from filter_subset ..)
  have u (q) (hq : q ∈ s \ t) : q ≤ cutoff L :=
    le_of_not_gt fun g => (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,g⟩)
  have small : bill (s \ t) ≤ (cutoff L:ℝ)^2 := by
    calc
      _ ≤ ∑ _q ∈ s \ t, (cutoff L:ℝ) := sum_le_sum fun q hq =>
        (log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (u q hq))
      _ ≤ _ := by
        have sub : s \ t ⊆ Ioc 0 (cutoff L) := fun q hq => mem_Ioc.mpr ⟨(hs q (mem_sdiff.mp hq).1).1.pos,u q hq⟩
        have b := card_le_card sub
        rw [Nat.card_Ioc,Nat.sub_zero] at b
        rw [sum_const,nsmul_eq_mul,sq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)
  unfold net quote
  change bill t + _ ≤ _ ∧ _ ≤ bill t + _ + _
  constructor <;> linarith [bill_pos (s \ t)]

end
end ShiftGap.Price.Shortlist
