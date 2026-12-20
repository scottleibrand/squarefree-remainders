import StopRate

/-! A sufficient condition involving only the orders of two. The hypothesis
is uniform over finite sets, so no convention about divergent sums is needed. -/
namespace ShiftGap.Rankin
open Finset Real Branch Filter
noncomputable section
open scoped Classical

def density (q : ℕ) : ℝ := 1 / (period q:ℝ)

def reserve : Prop :=
  ∃ rho : ℝ, rho < 1 ∧
    ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → ∑ q ∈ s, density q ≤ rho

def hits (L n q : ℕ) := (range L).filter (fun i => Hit q n (1+i))

theorem hit_bound (L n : ℕ) {q : ℕ} (pr : Allowed q) :
    ((hits L n q).card:ℝ) ≤ (L:ℝ)*density q + 1 := by
  by_cases ex : ∃ e, Hit q n e
  · obtain ⟨e,hit⟩ := ex
    have sub : hits L n q ⊆ WeightedGap.ap 1 L (period q) e := by
      intro i hi
      obtain ⟨h,t⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h,(periodic pr).mp (Nat.ModEq.trans t (Nat.ModEq.symm hit))⟩
    rw [density,mul_one_div]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans
      (WeightedGap.apBounds 1 L (period q) e (finOrder pr).orderOf_pos).2
  have emp : hits L n q = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun _ h => ex ⟨_,(mem_filter.mp h).2⟩)
  rw [emp,card_empty,Nat.cast_zero]
  unfold density;positivity

theorem cost_of_block {s : Finset ℕ} {L n : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (block : ∀ i < L, ∃ q ∈ s, obstructs powers n q i) :
    (L:ℝ) ≤ L * (∑ q ∈ s, density q) + s.card := by
  have sub : range L ⊆ s.biUnion (hits L n) := by
    intro i hi
    obtain ⟨q,hq,bad⟩ := block i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hi,bad⟩⟩
  have le := (card_le_card sub).trans card_biUnion_le
  rw [card_range] at le
  calc
    _ ≤ ∑ q ∈ s, ((hits L n q).card:ℝ) := by exact_mod_cast le
    _ ≤ ∑ q ∈ s, ((L:ℝ)*density q+1) := sum_le_sum (fun q hq => hit_bound _ _ (hs q hq))
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]

/-- Distinct factors make the cardinality error uniformly small relative to j. -/
lemma few {s : Finset ℕ} {j a : ℕ} (lim : a*2^a ≤ j)
    (hs : ∀ q ∈ s, Allowed q) (low : P s < 2^j) : a*s.card < 2*j := by
  let V := s.filter (fun q => 2^a ≤ q)
  let U := s.filter (fun q => ¬ 2^a ≤ q)
  have b : U ⊆ range (2^a) := fun _ h => mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
  have card : U.card ≤ 2^a := by simpa using card_le_card b
  have prod : 2^(a*V.card) ≤ P s := by
    rw [pow_mul]
    calc
      _ = ∏ _q ∈ V, 2^a := (prod_const ..).symm
      _ ≤ ∏ q ∈ V, q := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun _ h => (mem_filter.mp h).2)
      _ ≤ _ := prod_le_prod_of_subset_of_one_le (filter_subset ..) (fun q hq _ => (hs q hq).1.pos)
  have small := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (prod.trans_lt low)
  have total : V.card + U.card = s.card := card_filter_add_card_filter_not ..
  rw [← total,mul_add,two_mul]
  exact Nat.add_lt_add_of_lt_of_le small ((Nat.mul_le_mul_left a card).trans lim)

lemma eventually_expensive (h : reserve) :
    ∀ᶠ X : ℕ in atTop, ∀ n, ¬ light X n := by
  obtain ⟨rho,lt,cap⟩ := h
  obtain ⟨a,ha⟩ := exists_nat_gt (1/(1-rho))
  have da := sub_pos.mpr lt
  have ap : 0 < (a:ℝ) := (by positivity : 0 < 1/(1-rho)).trans ha
  have lb := (div_lt_iff₀ da).mp ha
  filter_upwards [eventually_ge_atTop (8^(a*2^a))] with X high
  let j := level X
  have big : a*2^a ≤ j := Nat.le_log_of_pow_le (by decide) high
  rintro n ⟨s,hs,low,block⟩
  have card : (a:ℝ)*s.card < ((2*j:ℕ):ℝ) := by exact_mod_cast few big hs low
  have need : ((2*j:ℕ):ℝ) ≤ ((2*j:ℕ):ℝ)*rho + s.card :=
    (cost_of_block hs block).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (cap s hs) (Nat.cast_nonneg _)) _)
  have le : ((2*j:ℕ):ℝ)*(1-rho) ≤ s.card := by linarith
  have c := mul_le_mul_of_nonneg_left le ap.le
  have d := mul_le_mul_of_nonneg_left lb.le (Nat.cast_nonneg (α:=ℝ) (2*j))
  nlinarith

/-- A sublinear power, conditional on a strict reserve in the reciprocal orders. -/
theorem conditional (h : reserve) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℕ in atTop,
      ∀ A : Finset ℕ, (∀ n ∈ A, n ≤ X) → (∀ n ∈ A, Odd n) →
      (∀ n ∈ A, Fails n) → (A.card:ℝ) ≤ D*(X:ℝ)^(2/3+ε) := by
  obtain ⟨D,hd,uniform⟩ := rate he
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_expensive h,eventually_gt_atTop 0] with X large pos
  exact fun _ up odd bad => uniform pos up odd bad (fun n _ => large n)

end
end ShiftGap.Rankin
