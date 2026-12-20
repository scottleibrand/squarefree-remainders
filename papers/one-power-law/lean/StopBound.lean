import StopTree
import Rate

namespace ShiftGap.Rankin
open Finset Real Branch
noncomputable section
open scoped Classical

/-- All tests have a positive remainder divisible by some odd prime square. -/
def failsAt (v : Shifts) (L n : ℕ) :=
  ∀ i < L, v i < n ∧ ∃ q, Allowed q ∧ obstructs v n q i

theorem tail_count {v : Shifts} {X L B : ℕ} {A : Finset ℕ}
    (hb : 0 < B) (hx : ∀ n ∈ A, n ≤ X)
    (fail : ∀ n ∈ A, failsAt v L n)
    (big : ∀ n ∈ A, ¬ bounded v L B n) :
    (A.card:ℝ) ≤ X * ((L:ℝ) / B) := by
  let V := fun i => A.filter (fun n => ∃ q > B, q^2 ∣ n-v i)
  have sub : ∀ n ∈ A, ∃ i ∈ range L, n ∈ V i := by
    intro n hn
    have ns := big n hn
    unfold bounded at ns
    push Not at ns
    obtain ⟨i,hi,miss⟩ := ns
    obtain ⟨hlt,q,hq,hit⟩ := fail n hn i hi
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hn,q,lt_of_not_ge (fun h => miss q h hq hit),
      (Nat.modEq_iff_dvd' hlt.le).mp hit⟩⟩
  calc
    _ ≤ ∑ i ∈ range L, ((V i).card:ℝ) := coverCard V sub
    _ ≤ ∑ _i ∈ range L, (X:ℝ) * (1 / (B:ℝ)) := by
      apply sum_le_sum
      intro i hi
      apply largeOne (t:=v i) hb
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨hx n ha,(fail n ha i (mem_range.mp hi)).1,hd⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

/-- Uniform in the shifts and the length. No hypothesis on multiplicative orders. -/
theorem general {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {v : Shifts} {X L B T : ℕ} {A : Finset ℕ},
    0 < B → 0 < T → (∀ n ∈ A, n ≤ X) →
    (∀ n ∈ A, failsAt v L n) → (∀ n ∈ A, ¬ cheap v L T n) →
    (A.card:ℝ) ≤ X * ((L:ℝ)/B) + price X B T ε * K := by
  obtain ⟨F,ok⟩ := exists_good (show 1 < 1+ε by linarith)
  refine ⟨cost F^F.card,one_le_pow₀ (cost_one _),?_⟩
  intro v X L B T A hb ht hx fail hard
  let S := A.filter (bounded v L B)
  let D := A.filter (fun n => ¬ bounded v L B n)
  have hs : S ⊆ A := filter_subset ..
  have hd : D ⊆ A := filter_subset ..
  have large := tail_count (A:=D) (L:=L) (v:=v) hb
    (fun n hn => hx n (hd hn)) (fun n hn => fail n (hd hn)) (fun _ h => (mem_filter.mp h).2)
  have small := tree (v:=v) (L:=L) (B:=B) he.le ok ht ∅ S (by simp [valid])
    (by rw [P,prod_empty];exact Nat.mul_pos hb ht) (by simp [Pattern]) (fun n hn => hx n (hs hn))
    (fun n hn => hard n (hs hn)) (fun _ h => (mem_filter.mp h).2)
  rw [empty] at small
  have c : A.card = S.card + D.card := (card_filter_add_card_filter_not ..).symm
  rw [c,Nat.cast_add,add_comm]
  exact add_le_add large small

def powers : Shifts := fun i => 2^(1+i)

theorem odd_tests {L n : ℕ} (h : Odd n) (fail : Fails n) (legal : 2^L < n) :
    failsAt powers L n := by
  intro i hi
  have lt : 2^(1+i) < n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : 1+i ≤ L)) legal
  obtain ⟨q,pr,hit,_⟩ := primeWitness h (by omega : 0 < 1+i) lt (fail _ (by omega) lt)
  exact ⟨lt,q,pr,hit⟩

theorem finite {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {X L B T : ℕ} {A : Finset ℕ},
    0 < B → 0 < T → (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
    (∀ n ∈ A, Fails n) → (∀ n ∈ A, ¬ cheap powers L T n) →
    (A.card:ℝ) ≤ 2^L + X * ((L:ℝ)/B) + price X B T ε * K := by
  obtain ⟨K,one,gen⟩ := general he
  refine ⟨K,one,?_⟩
  intro X L B T A hb ht hx odd bad hard
  let S := A.filter (fun n => 2^L < n)
  let I := A.filter (fun n => ¬ 2^L < n)
  have sub : S ⊆ A := filter_subset ..
  have sm : I ⊆ Ioc 0 (2^L) := by
    intro n hn
    obtain ⟨ha,le⟩ := mem_filter.mp hn
    obtain ⟨i,hi⟩ := odd n ha
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have card : I.card ≤ 2^L := by simpa using card_le_card sm
  have bound := gen (v:=powers) (L:=L) (A:=S) hb ht (fun n hn => hx n (sub hn))
    (fun n hn => odd_tests (odd n (sub hn)) (bad n (sub hn)) (mem_filter.mp hn).2)
    (fun n hn => hard n (sub hn))
  have c : A.card = S.card + I.card := (card_filter_add_card_filter_not ..).symm
  rw [c,Nat.cast_add,add_comm,add_assoc]
  exact add_le_add (by exact_mod_cast card) bound

end
end ShiftGap.Rankin
