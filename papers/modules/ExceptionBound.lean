import Adaptive

namespace ShiftGap
open Finset
noncomputable section

def BadBlock (b L n : ℕ) : Prop :=
  ∀ i < L, 2^(b+i) < n ∧ ¬ Squarefree (n-2^(b+i))

theorem multiples {q X t : ℕ} {A : Finset ℕ}
    (h : ∀ n ∈ A, n ≤ X ∧ t < n ∧ q^2 ∣ n-t) : (A.card : ℝ) ≤ X * wt q := by
  have le : A.card ≤ (Ioc 0 (X / q^2)).card := by
    apply card_le_card_of_injOn (fun n => (n-t) / q^2)
    · intro n hn
      obtain ⟨hX,ht,hd⟩ := h n hn
      apply mem_Ioc.mpr
      constructor
      · have hmul := Nat.mul_div_cancel' hd
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, mul_zero] at hmul
        omega
      · exact Nat.div_le_div_right (by omega)
    intro n hn m hm he
    obtain ⟨_,ht,hd⟩ := h n hn
    obtain ⟨_,ht',hd'⟩ := h m hm
    have h1 := Nat.mul_div_cancel' hd
    have h2 := Nat.mul_div_cancel' hd'
    change (n-t)/q^2 = (m-t)/q^2 at he
    rw [he,h2] at h1
    omega
  rw [Nat.card_Ioc,Nat.sub_zero] at le
  calc
    _ ≤ ((X/q^2 : ℕ) : ℝ) := by exact_mod_cast le
    _ ≤ (X:ℝ) / ↑(q^2) := Nat.cast_div_le
    _ = _ := by rw [Nat.cast_pow]; unfold wt; ring

theorem largeOne {B X t : ℕ} {A : Finset ℕ} (hb : 0 < B)
    (h : ∀ n ∈ A, n ≤ X ∧ t < n ∧ ∃ q > B, q^2 ∣ n-t) :
    (A.card : ℝ) ≤ X * (1 / (B:ℝ)) := by
  classical
  let F := fun q => A.filter (fun n => q^2 ∣ n-t)
  have sub : ∀ n ∈ A, ∃ q ∈ Ioc B X, n ∈ F q := by
    intro n hn
    obtain ⟨hx,ht,q,hq,hd⟩ := h n hn
    have hh := Nat.le_of_dvd (by omega : 0 < n-t) hd
    have lo : q ≤ q^2 := Nat.le_self_pow (by decide) q
    exact ⟨q,mem_Ioc.mpr ⟨hq,by omega⟩,mem_filter.mpr ⟨hn,hd⟩⟩
  calc
    _ ≤ ∑ q ∈ Ioc B X, ((F q).card : ℝ) := coverCard F sub
    _ ≤ ∑ q ∈ Ioc B X, X * wt q := by
      apply sum_le_sum
      intro q _
      apply multiples (t:=t)
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨(h n ha).1,(h n ha).2.1,hd⟩
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (tail B X hb) (by positivity)

theorem largePart {A : Finset ℕ} {X b B L : ℕ} (hb : 0 < b) (hB : 0 < B)
    (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n) (bad : ∀ n ∈ A, BadBlock b L n)
    (big : ∀ n ∈ A, ¬SmallFailures b L B n) :
    (A.card : ℝ) ≤ X * ((L:ℝ) / B) := by
  classical
  let F := fun i => A.filter (fun n => ∃ q > B, q^2 ∣ n-2^(b+i))
  have sub : ∀ n ∈ A, ∃ i ∈ range L, n ∈ F i := by
    intro n hn
    have notsmall := big n hn
    unfold SmallFailures at notsmall
    push Not at notsmall
    obtain ⟨i,hi,miss⟩ := notsmall
    obtain ⟨hlt,nsq⟩ := bad n hn i hi
    obtain ⟨q,hq,hit,hd⟩ := primeWitness (ho n hn) (by omega) hlt nsq
    have hlarge : B < q := lt_of_not_ge fun he => miss q he hq hit
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hn,q,hlarge,hd⟩⟩
  calc
    _ ≤ ∑ i ∈ range L, ((F i).card : ℝ) := coverCard F sub
    _ ≤ ∑ _i ∈ range L, (X:ℝ) * (1 / (B:ℝ)) := by
      apply sum_le_sum
      intro i hi
      apply largeOne (t:=2^(b+i)) hB
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨hx n ha,(bad n ha i (mem_range.mp hi)).1,hd⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- Unconditional finite upper bound for any collection of odd integers with
a window of failures and no covering subfamily of fewer than R prime squares. -/
theorem exceptionBound {A : Finset ℕ} {X b B L R : ℕ}
    (hb : 0 < b) (hB : 0 < B) (hr : 0 < R) (hl : 2^(R-1) ≤ L)
    (size : (B^2)^R ≤ X)
    (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n)
    (bad : ∀ n ∈ A, BadBlock b L n) (nc : ∀ n ∈ A, NoSmallCover R n) :
    (A.card : ℝ) ≤ X * ((L:ℝ) / B + 2 * (2 * Real.exp 2 / R)^R) := by
  classical
  let S := A.filter (SmallFailures b L B)
  let T := A.filter (fun n => ¬SmallFailures b L B n)
  have part : A.card = S.card + T.card := (card_filter_add_card_filter_not ..).symm
  have hs : S ⊆ A := filter_subset ..
  have ht : T ⊆ A := filter_subset ..
  have small := smallTree hr hl R ∅ S (by simp) (by simp)
    (X:=X) (B:=B) (b:=b) (by simpa [modulus] using size) (by simp [Pattern])
    (fun n hn => hx n (hs hn)) (fun n hn => nc n (hs hn)) (fun n hn => (mem_filter.mp hn).2)
  have large := largePart (X:=X) (A:=T) hb hB (fun n hn => hx n (ht hn))
    (fun n hn => ho n (ht hn)) (fun n hn => bad n (ht hn)) (fun n hn => (mem_filter.mp hn).2)
  simp only [modulus,prod_empty,Nat.cast_one,div_one] at small
  have eq : Real.exp (R:ℝ) ^ 2 = Real.exp 2 ^ R := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  calc
    _ = (T.card:ℝ) + S.card := by rw [part,Nat.cast_add,add_comm]
    _ ≤ X * ((L:ℝ) / B) + 2 * X * budget R ∅ * (2 / (R:ℝ))^R := add_le_add large small
    _ ≤ X * ((L:ℝ) / B) + 2 * X * Real.exp R ^ 2 * (2 / (R:ℝ))^R := by
      gcongr
      exact initial_budget R
    _ = _ := by rw [eq,div_pow,div_pow,mul_pow]; ring

end
end ShiftGap
