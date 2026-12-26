import PlusCover
import Mathlib.Data.Nat.Choose.Bounds

/-! Each fixed binary height uses one tree. The number of heights
and the number of large-square blocks each fit a factor 2^j. The
previous exceptional exponent, including its arbitrary ε, survives. -/
namespace PlusRow
open Finset ShiftGap ShiftGap.Rankin ShiftGap.Branch PairBound Filter Real
open scoped Classical
noncomputable section
variable {B H j k : ℕ} {δ ε : ℝ} {A F : Finset ℕ}

lemma combine (s : Triple.Deck k j (2^j)) (kp : 1 ≤ k)
    (dp : 0 < δ) (ok : thin F (1+Three.tax k) δ) (count : 709*k ≤ 2^j)
    (size : ∀ n ∈ A, n ≤ (2^j)^(709*k))
    (lower : ∀ n ∈ A, 2^H < n)
    (need : ∀ n ∈ A, ¬crowded k j H n →
      thick (reflected H) (fun q => B < q) H ((2^j)^(137*k)) ((2^j)^(286*k)) δ n) :
    (A.card:ℝ) ≤ (1+2*cost F^F.card)*((2:ℝ)^j)^(423*k+36) := by
  let R := (2:ℕ)^j
  let D := A.filter (crowded k j H)
  let E := A.filter fun n => ¬crowded k j H n
  have d : D.card ≤ R^(423*k+36) := by
    refine (crowded_count s (fun n h => size n (mem_filter.mp h).1)
      (fun n h => lower n (mem_filter.mp h).1) (fun n h => (mem_filter.mp h).2)).trans ?_
    rw [show 423*k+36=423*k+35+1 by omega,pow_succ]
    exact Nat.mul_le_mul_left _ count
  have e := many_tree (B:=R^(137*k)) (T:=R^(286*k))
    (show 0 ≤ Three.tax k by unfold Three.tax;positivity) dp ok
    (show 0 < R^(286*k) by unfold R;positivity) ∅ E (by simp [valid]) (G:=fun q => B < q) (by simp)
    (by rw [P,prod_empty];exact Nat.mul_pos (by unfold R;positivity) (by unfold R;positivity)) (by simp [Pattern])
    (fun n h => size n (mem_filter.mp h).1) (v:=reflected H) (L:=H)
    (fun n h => need n (mem_filter.mp h).1 (mem_filter.mp h).2)
  rw [empty,Three.price_box kp (by positivity)] at e
  have eq : A.card = D.card+E.card := (card_filter_add_card_filter_not ..).symm
  rw [eq,Nat.cast_add,add_mul,one_mul]
  apply add_le_add (by exact_mod_cast d)
  have le : (R:ℝ)^(423*k+1) ≤ ((2:ℝ)^j)^(423*k+36) := by
    rw [show (R:ℝ)= (2:ℝ)^j by unfold R;push_cast;rfl]
    exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
  rw [mul_right_comm] at e
  exact e.trans (mul_le_mul_of_nonneg_left le (by have := cost_one F;positivity))

lemma heights (k : ℕ) : ∀ᶠ j : ℕ in atTop, j*(709*k) ≤ 2^j ∧ 709*k ≤ 2^j := by
  filter_upwards [eventually_ge_atTop (2*(709*k)+1)] with j le
  have h : j*(709*k) ≤ 2^j := by
    refine le_trans ?_ (Nat.choose_le_two_pow j 2)
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide),mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨h,(Nat.le_mul_of_pos_left _ (by omega : 0 < j)).trans h⟩

lemma bound (kp : 1 ≤ k) (dp : 0 < δ) (B : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ j : ℕ in atTop, Three.Valid (210*k) j D (row B δ) := by
  let K := 210*k
  have p : 1 ≤ K := by unfold K;omega
  have ep : 0 < Three.tax K := by unfold Three.tax;positivity
  obtain ⟨F,hf⟩ := exists_thin (by linarith : (1:ℝ) < 1+Three.tax K) dp
  let D := 1+2*cost F^F.card
  have d : 1 ≤ D := le_add_of_nonneg_right (by have := cost_one F; positivity)
  refine ⟨D,lt_of_lt_of_le zero_lt_one d,?_⟩
  filter_upwards [Triple.deck kp,heights K,plentiful p dp B] with j deck cap quota
  intro A size prop
  let J := j*(709*K)
  let L := range J
  let U := fun H => A.filter (fun n => Nat.log 2 n = H)
  have top (n) (hn : n ∈ A) : 2^(Nat.log 2 n) < n := (prop n hn).1
  have covers (n) (hn : n ∈ A) : ∃ H ∈ L, n ∈ U H := by
    refine ⟨Nat.log 2 n,mem_range.mpr ?_,mem_filter.mpr ⟨hn,rfl⟩⟩
    have e : n ≤ (2:ℕ)^J := by rw [show J=j*(709*K) from rfl,pow_mul];exact size n hn
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ((top n hn).trans_le e)
  have c (H) (h : H ∈ L) : ((U H).card:ℝ) ≤ D*((2:ℝ)^j)^(423*K+36) := by
    by_cases lo : j*(286*K) ≤ H
    · apply combine deck p dp hf cap.2 (fun n hn => size n (mem_filter.mp hn).1)
      · intro n hn
        obtain ⟨m,e⟩ := mem_filter.mp hn
        exact e ▸ top n m
      intro n hn
      obtain ⟨m,e⟩ := mem_filter.mp hn
      exact quota H lo (mem_range.mp h).le n e (prop n m)
    have sub : U H ⊆ range (2^(H+1)) := by
      intro n hn
      rw [mem_range,← (mem_filter.mp hn).2]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have b := card_le_card sub
    rw [card_range] at b
    apply le_trans _ (le_mul_of_one_le_left (by positivity) d)
    rw [← pow_mul]
    exact_mod_cast b.trans (Nat.pow_le_pow_right (by decide)
      ((show H+1 ≤ j*(286*K) by omega).trans (Nat.mul_le_mul_left _ (by omega : 286*K ≤ 423*K+36))))
  refine (coverCard U covers).trans ((sum_le_sum c).trans ?_)
  rw [sum_const,nsmul_eq_mul,show L.card = J from card_range J,
    show 423*(210*k)+37=423*K+36+1 by unfold K;omega,pow_succ ((2:ℝ)^j) (423*K+36),
    ← mul_assoc D, mul_comm (J:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast cap.1 : (J:ℝ) ≤ (2:ℝ)^j) (by positivity)

theorem count (dp : 0 < δ) (B : ℕ) (ep : 0 < ε) :
    globalCount (row B δ) (423/709+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ ep).mp (by linarith : 1/ε < k)
  obtain ⟨D,dp,bd⟩ := bound kp.le dp B
  apply Three.promote (by omega : 1 ≤ 210*k) dp bd (by positivity)
  push_cast
  linarith

#print axioms count
end
end PlusRow
