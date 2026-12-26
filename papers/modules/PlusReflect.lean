import PlusLoad

/-! Evaluate the old convolution estimates at a common representative
of the negative shift. The representative is used only for congruences.
The tree and the size of the exceptional set still use actual heights. -/
namespace PlusRow
open Finset ShiftGap ShiftGap.Rankin ShiftGap.Branch PairBound Filter Real
open Spread Representation
open scoped Classical
noncomputable section
variable {B H L R n m y i q r : ℕ} {δ : ℝ}

def pad (B L : ℕ) := (2^(2*L)+B).factorial^2 * 2^L

lemma pad_ge (B L : ℕ) : 2^L ≤ pad B L :=
  Nat.le_mul_of_pos_left _ (pow_pos (Nat.factorial_pos _) _)

lemma neg (pr : 0 < q) (up : q ≤ 2^(2*L)+B) (le : y ≤ pad B L) (m : ℕ) :
    m ≡ pad B L-y [MOD q^2] ↔ q^2 ∣ y+m := by
  have vd : q^2 ∣ pad B L :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial pr up) _) _
  have eq : y+(pad B L-y) ≡ 0 [MOD q^2] := by rw [Nat.add_sub_of_le le]; exact vd.modEq_zero_nat
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (h.add_left y).trans eq,
    fun h => Nat.ModEq.add_left_cancel' y (h.trans eq.symm)⟩

lemma plusHit (lt : i < L) (q y : ℕ) :
    obstructs (reflected L) (2^L+y) q i ↔ q^2 ∣ y+powers i := by
  have a := fit lt
  rw [obstructs,reflected,Nat.modEq_iff_dvd' (by omega)]
  rw [show 2^L+y-(2^L-powers i)=y+powers i by omega]

lemma affordable (cost : localBound (fun q => B < q) L (2^(2*H)) (pad B L-y) (3*δ))
    (le : y ≤ pad B L) (hi : L ≤ 2*H) : light B L (2^L+y) δ := by
  intro s hs sel cheap
  refine (remain cost hs sel (cheap.trans_le (Nat.pow_le_pow_right (by decide) hi))).trans (add_le_add_left ?_ _)
  rw [Nat.cast_le]
  apply card_le_card
  intro i hi
  obtain ⟨l,h⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨l,?_⟩
  intro q hq hit
  have qp := (hs q hq).1.pos
  have t : q ∣ P s := dvd_prod_of_mem (fun v => v) hq
  have small : q ≤ 2^(2*L)+B :=
    (Nat.le_of_dvd (prod_pos (fun a ha => (hs a ha).1.pos) : 0 < P s) t).trans
      (cheap.le.trans ((Nat.pow_le_pow_right (by decide) (by omega : L ≤ 2*L)).trans (Nat.le_add_right ..)))
  exact h _ hq ((neg qp small le _).mpr ((plusHit (mem_range.mp l) q y).mp hit))

def tally (B L y : ℕ) := ((struck B L (2^L+y)).card:ℝ)

lemma tally_high (B L y : ℕ) : tally B L y ≤ L := by
  rw [tally,Nat.cast_le]
  exact (card_le_card (filter_subset ..)).trans_eq (card_range _)

theorem tally_bound (t : Tail r B δ) (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ)
    (dp : 0 < δ) (big : 2^(2*R) ≤ H) (hi : L ≤ 2*H) (yp : 0 < y) (low : y < 2^L)
    (good : ¬row B δ (2^L+y)) :
    tally B L y ≤ (5*δ + weight B H (pad B L-y)/δ)*L := by
  have nn := weight_nn B H (pad B L-y)
  have lp : (0:ℝ) ≤ L := by positivity
  by_cases cheap : weight B H (pad B L-y) ≤ δ
  · have e := affordable (budget t rp small big cheap) (low.le.trans (pad_ge B L)) hi
    have limit : tally B L y ≤ 5*δ*L := by
      by_contra! u
      apply good
      unfold row
      rw [Nat.log_eq_of_pow_le_of_lt_pow (show 2^L ≤ 2^L+y by omega) (by rw [pow_succ];omega)]
      exact ⟨by omega,e,u⟩
    exact limit.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_nonneg nn dp.le)) lp)
  have high : 1 ≤ weight B H (pad B L-y)/δ := (one_le_div dp).mpr (le_of_not_ge cheap)
  exact (tally_high ..).trans (le_mul_of_one_le_left lp (by linarith))

#print axioms tally_bound
end
end PlusRow
