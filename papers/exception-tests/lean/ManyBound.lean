import ManyTree
import StopRate

/-! Quantitative comparison of the actual number of successes with the
number surviving a finite choice of primes, for arbitrary subfamilies. -/
namespace ShiftGap.Rankin
open Finset Real Branch
noncomputable section
open scoped Classical

def passes (G : Family) (L n : ℕ) :=
  (range L).filter (fun i => powers i < n ∧ ∀ q, Allowed q → G q → ¬Hit q n (1+i))

def largeHit (L B n : ℕ) :=
  ∃ i < L, powers i < n ∧ ∃ q > B, q^2 ∣ n-powers i

def shortage (G : Family) (L T : ℕ) (β : ℝ) (n : ℕ) :=
  ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → (∀ q ∈ s, G q) → P s < T →
    (untouched powers L n s).Nonempty ∧
    ((passes G L n).card:ℝ) ≤ (untouched powers L n s).card * (1-β)

theorem large_count {X L B : ℕ} {A : Finset ℕ} (hb : 0 < B)
    (hx : ∀ n ∈ A, n ≤ X) (big : ∀ n ∈ A, largeHit L B n) :
    (A.card:ℝ) ≤ X * ((L:ℝ)/B) := by
  let V := fun i => A.filter (fun n => powers i < n ∧ ∃ q > B, q^2 ∣ n-powers i)
  have sub : ∀ n ∈ A, ∃ i ∈ range L, n ∈ V i := by
    intro n hn
    obtain ⟨i,hi,h⟩ := big n hn
    exact ⟨i,mem_range.mpr hi,mem_filter.mpr ⟨hn,h⟩⟩
  calc
    _ ≤ ∑ i ∈ range L, ((V i).card:ℝ) := coverCard V sub
    _ ≤ ∑ _i ∈ range L, (X:ℝ) * (1 / (B:ℝ)) := by
      apply sum_le_sum
      intro i _
      apply largeOne (t:=powers i) hb
      intro n hn
      obtain ⟨ha,hd⟩ := mem_filter.mp hn
      exact ⟨hx n ha,hd⟩
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];ring

lemma force {G : Family} {L B T n : ℕ} {β : ℝ}
    (h : shortage G L T β n) (legal : 2^L < n) (no : ¬largeHit L B n) :
    thick powers G L B T β n := by
  intro s hs sel low
  obtain ⟨ne,cost⟩ := h s (fun q hq => (hs q hq).1) sel low
  let I := untouched powers L n s
  let f := needed powers G B n
  have sub : I.filter (fun i => ¬ f i) ⊆ passes G L n := by
    intro i hi
    obtain ⟨hI,nf⟩ := mem_filter.mp hi
    have rng := (mem_filter.mp hI).1
    have lt : powers i < n := lt_of_le_of_lt
      (Nat.pow_le_pow_right (by decide) (by have := mem_range.mp rng;omega : 1+i ≤ L)) legal
    refine mem_filter.mpr ⟨rng,lt,?_⟩
    intro q ok gq hit
    rcases le_or_gt q B with le|gt
    · exact nf ⟨q,le,ok,gq,hit⟩
    exact no ⟨i,mem_range.mp rng,lt,q,gt,(Nat.modEq_iff_dvd' lt.le).mp hit⟩
  have hi : ((I.filter (fun i => ¬ f i)).card:ℝ) ≤ I.card*(1-β) :=
    (Nat.cast_le.mpr (card_le_card sub)).trans cost
  have eq : ((I.filter f).card:ℝ) + (I.filter (fun i => ¬ f i)).card = I.card := by
    exact_mod_cast card_filter_add_card_filter_not f
  refine ⟨ne,?_⟩
  change I.card * β ≤ ((I.filter f).card:ℝ)
  linarith

theorem many_finite {ε β : ℝ} (he : 0 < ε) (hp : 0 < β) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {G : Family} {X L B T : ℕ} {A : Finset ℕ},
    0 < B → 0 < T → (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, 0 < n) →
    (∀ n ∈ A, shortage G L T β n) →
    (A.card:ℝ) ≤ 2^L + X * ((L:ℝ)/B) + price X B T ε * K := by
  obtain ⟨F,ok⟩ := exists_thin (show 1 < 1+ε by linarith) hp
  refine ⟨cost F^F.card,one_le_pow₀ (cost_one _),?_⟩
  intro G X L B T A hb ht hx pos hard
  let S := A.filter (fun n => 2^L < n)
  let I := A.filter (fun n => ¬ 2^L < n)
  let D := S.filter (largeHit L B)
  let V := S.filter (fun n => ¬largeHit L B n)
  have sd : D ⊆ A := Subset.trans (filter_subset ..) (filter_subset ..)
  have sv : V ⊆ A := Subset.trans (filter_subset ..) (filter_subset ..)
  have sm : I ⊆ Ioc 0 (2^L) := by
    intro n hn
    obtain ⟨ha,le⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨pos n ha,le_of_not_gt le⟩
  have card : I.card ≤ 2^L := by simpa using card_le_card sm
  have big := large_count (L:=L) (A:=D) hb
    (fun n hn => hx n (sd hn)) (fun _ h => (mem_filter.mp h).2)
  have small := many_tree (v:=powers) (G:=G) (L:=L) (B:=B) he.le hp ok ht ∅ V
    (by simp [valid]) (by simp) (by rw [P,prod_empty];exact Nat.mul_pos hb ht)
    (by simp [Pattern]) (fun n hn => hx n (sv hn)) (fun n hn => force
      (hard n (sv hn)) (mem_filter.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2)
  rw [empty] at small
  have c : A.card = S.card + I.card := (card_filter_add_card_filter_not ..).symm
  have d : S.card = D.card + V.card := (card_filter_add_card_filter_not ..).symm
  rw [c,d,Nat.cast_add,Nat.cast_add,add_comm _ (I.card:ℝ),add_assoc]
  exact add_le_add (by exact_mod_cast card) (add_le_add big small)

theorem many_rate {ε β : ℝ} (he : 0 < ε) (hp : 0 < β) :
    ∃ D : ℝ, 0 < D ∧ ∀ {G : Family} {X : ℕ} {A : Finset ℕ},
    0 < X → (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, 0 < n) →
    (∀ n ∈ A, shortage G (2*level X) (2^level X) β n) →
    (A.card:ℝ) ≤ D * (X:ℝ)^(2/3+ε) := by
  obtain ⟨K,hk,bd⟩ := many_finite he hp
  refine ⟨C K ε,positive hk he,?_⟩
  intro G X A hx up pos hard
  exact (bd (B:=2^level X) (L:=2*level X) (T:=2^level X)
    (by positivity) (by positivity) up pos hard).trans (calc_rate hx hk he)

end
end ShiftGap.Rankin
