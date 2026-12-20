import RepresentationAccuracy

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Work on one common tuple space for all large inputs up to X.
The factor from the number of shifts cancels on summing the bills. -/

def notice (B : ℕ) (δ : ℝ) (n : ℕ) (w : List ℕ) :=
  shift w ≤ n ∧ thinRow B δ (n-shift w)

lemma bill_up (le : L ≤ j) (win : Window m L n) :
    bills B L m n δ ≤ ∑ w ∈ tuples j m, flag (notice B δ n w) := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (tuples_mono le m)
    (fun _ _ _ => nn (notice B δ n _)))
  apply sum_le_sum
  intro w hw
  unfold notice
  simp only [(inside win hw).1.le,true_and,le_refl]

lemma translate_notice (bd : ∀ U : Finset ℕ, (∀ x ∈ U, x ≤ X) →
    (∀ x ∈ U, thinRow B δ x) → (U.card:ℝ) ≤ C)
    (up : ∀ n ∈ S, n ≤ X) (w : List ℕ) :
    ∑ n ∈ S, flag (notice B δ n w) ≤ C := by
  let U := S.filter fun n => notice B δ n w
  let f := fun n => n-shift w
  have inj : Set.InjOn f U := by
    intro x hx y hy eq
    have a := (mem_filter.mp hx).2.1
    have b := (mem_filter.mp hy).2.1
    unfold f at eq
    omega
  have c := bd (U.image f) (fun _ h => by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h
    exact (Nat.sub_le _ _).trans (up _ (mem_filter.mp hn).1))
    (fun _ h => by
      obtain ⟨n,hn,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hn).2.2)
  rw [card_image_of_injOn inj] at c
  rw [flag_sum]
  exact c

def deviate (B T k : ℕ) (δ : ℝ) (n : ℕ) :=
  Odd n ∧ 12*δ < |actual k n - model B T k n|

theorem charged (t : Tail r B δ) (many : r ≤ m)
    (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ) (dp : 0 < δ) (per : cycle B T)
    (prep : Ready m T R (Nat.log 2 n) δ)
    (lo : a ≤ Nat.log 2 n) (hi : Nat.log 2 n ≤ 4*a)
    (bad : deviate B T (m+1) δ n) :
    δ*((4*a:ℕ):ℝ)^m ≤ (8:ℝ)^m * ∑ w ∈ tuples (4*a) m, flag (notice B δ n w) := by
  let L := cutLength m T (Nat.log 2 n)
  have miss : δ*(L:ℝ)^m < bills B L m n δ :=
    lt_of_not_ge fun bd => bad.2.not_ge (accuracy t many rp small dp per bad.1 prep bd)
  have le : L ≤ 4*a := (cut_small ..).trans hi
  have up := bill_up (B:=B) (δ:=δ) le (room_for_all bad.1.pos prep)
  have bd : ((4*a:ℕ):ℝ) ≤ 8*(L:ℝ) := by
    have half : Nat.log 2 n + 1 ≤ 2*L := prep.twice
    exact_mod_cast (show 4*a ≤ 8*L by omega)
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) bd m) dp.le)
  rw [mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (miss.le.trans up) (by positivity)

theorem transfer (t : Tail r B δ) (many : r ≤ m)
    (rp : 0 < R) (small : 1/(R:ℝ) ≤ δ) (dp : 0 < δ) (per : cycle B T)
    (ap : 0 < a) (prep : ∀ j ≥ a, Ready m T R j δ)
    (bd : ∀ U : Finset ℕ, (∀ x ∈ U, x ≤ X) →
      (∀ x ∈ U, thinRow B δ x) → (U.card:ℝ) ≤ C)
    (up : ∀ n ∈ S, n ≤ X) (le : X ≤ 2^(4*a))
    (large : ∀ n ∈ S, 2^a < n) (bad : ∀ n ∈ S, deviate B T (m+1) δ n) :
    size S ≤ (8:ℝ)^m/δ*C := by
  have lo (n) (hn : n ∈ S) := Nat.le_log_of_pow_le (by decide : 1 < 2) (large n hn).le
  have hi (n) (hn : n ∈ S) : Nat.log 2 n ≤ 4*a := by
    apply (Nat.log_mono_right ((up n hn).trans le)).trans
    rw [Nat.log_pow (by decide : 1 < 2)]
  have h := sum_le_sum (s:=S) fun n hn =>
    charged t many rp small dp per (prep _ (lo n hn)) (lo n hn) (hi n hn) (bad n hn)
  rw [sum_scale,← mul_sum,sum_comm] at h
  have c := (sum_le_sum (s:=tuples (4*a) m) fun w _ => translate_notice bd up w)
  rw [sum_scale,tuples_size] at c
  apply le_of_mul_le_mul_right _ (by positivity : 0 < δ*((4*a:ℕ):ℝ)^m)
  exact h.trans ((mul_le_mul_of_nonneg_left c (by positivity)).trans_eq (by field_simp))

end
end Representation
