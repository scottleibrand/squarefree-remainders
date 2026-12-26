import AllLegal

namespace ShiftGap.Rankin
open Finset Real Branch Filter
noncomputable section
open scoped Classical

theorem large_window {X : ℕ} (xp : 0 < X) {A : Finset ℕ} {F : Finset ℕ} {G : Family}
    {β ε : ℝ} (hp : 0 < β) (he : 0 < ε) (ok : thin F (1+ε) β)
    (hx : ∀ n ∈ A, n ≤ X) (pos : ∀ n ∈ A, 0 < n)
    (force : ∀ n ∈ A, 2^(2*level X) < n → ¬largeHit (4*level X) (2^level X) n →
      thick powers G (4*level X) (2^level X) (2^level X) β n) :
    (A.card:ℝ) ≤ 2*C (cost F^F.card) ε * (X:ℝ)^(2/3+ε) := by
  let j := level X
  let B := (2:ℕ)^j
  let S := A.filter (fun n => 2^(2*j) < n)
  let I := A.filter (fun n => ¬ 2^(2*j) < n)
  let D := S.filter (largeHit (4*j) B)
  let V := S.filter (fun n => ¬largeHit (4*j) B n)
  have hb : 0 < B := by unfold B;positivity
  have sd : D ⊆ A := Subset.trans (filter_subset ..) (filter_subset ..)
  have sv : V ⊆ A := Subset.trans (filter_subset ..) (filter_subset ..)
  have sm : I ⊆ Ioc 0 (2^(2*j)) := by
    intro n hn
    obtain ⟨ha,le⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨pos n ha,le_of_not_gt le⟩
  have card : I.card ≤ 2^(2*j) := by simpa using card_le_card sm
  have big := large_count (L:=4*j) (A:=D) hb
    (fun n hn => hx n (sd hn)) (fun _ h => (mem_filter.mp h).2)
  have small := many_tree (v:=powers) (G:=G) (L:=4*j) (B:=B) he.le hp ok hb ∅ V
    (by simp [valid]) (by simp) (by rw [P,prod_empty];exact Nat.mul_pos hb hb)
    (by simp [Pattern]) (fun n hn => hx n (sv hn)) (fun n hn => force
      n (sv hn) (mem_filter.mp (mem_filter.mp hn).1).2 (mem_filter.mp hn).2)
  rw [empty] at small
  have c : A.card = S.card + I.card := (card_filter_add_card_filter_not ..).symm
  have d : S.card = D.card + V.card := (card_filter_add_card_filter_not ..).symm
  rw [c,d,Nat.cast_add,Nat.cast_add,add_comm _ (I.card:ℝ),← add_assoc,mul_assoc]
  have hk : 1 ≤ cost F^F.card := one_le_pow₀ (cost_one _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (calc_rate xp hk he) (by norm_num : (0:ℝ) ≤ 2))
  have c' : (I.card:ℝ) ≤ (2:ℝ)^(2*j) := by exact_mod_cast card
  have t : (X:ℝ) * (((4*j:ℕ):ℝ)/B) = 2*(X:ℝ)*(((2*j:ℕ):ℝ)/B) := by push_cast;ring
  rw [t] at big
  change _ ≤ 2*((2:ℝ)^(2*j)+X*(((2*j:ℕ):ℝ)/B) + price X B B ε * cost F^F.card)
  linarith [Nat.cast_nonneg (α:=ℝ) I.card,Nat.cast_nonneg (α:=ℝ) V.card]

/-- A local mass bound is needed only for small-product subsets of the
primes active at the individual n. No conclusion about Wieferich primes
is used to prove this counting theorem. -/
theorem all_rate {rho η ε : ℝ} (margin : rho+η < 1) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (G : Family) (A : Finset ℕ), (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, 0 < n) →
      (∀ n ∈ A, localBound G (length n) (2^level X) n rho) →
      (∀ n ∈ A, ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*η) →
      (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨a,β,ap,bp,_,slack⟩ := choose_slack margin
  have hp : 0 < β/2 := by positivity
  obtain ⟨F,ok⟩ := exists_thin (show 1 < 1+ε by linarith) hp
  have hk : 1 ≤ cost F^F.card := one_le_pow₀ (cost_one _)
  refine ⟨2*C (cost F^F.card) ε,mul_pos (by norm_num) (positive hk he),?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (8^(a*2^a)),
    eventually_ge_atTop (8^3)] with X xp size init
  intro G A up pos load small
  have bg : a*2^a ≤ level X := Nat.le_log_of_pow_le (by decide) size
  have big : 3 ≤ level X := Nat.le_log_of_pow_le (by decide) init
  exact large_window (G:=G) xp hp he ok up pos (fun n hn lo no =>
    legal_thick bg ap bp slack big lo (up n hn) (load n hn) (small n hn) no)

end
end ShiftGap.Rankin
