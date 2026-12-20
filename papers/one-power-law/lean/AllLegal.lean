import ManyRate

/-! All legal positive powers, including the last third.
An integer up to X has its own set of legal tests. The tree only needs a
common list containing them, and a positive proportion needed at each node. -/
namespace ShiftGap.Rankin
open Finset Real Branch Filter
noncomputable section
open scoped Classical

def length (n : ℕ) := Nat.log 2 (n-1)

theorem legal {i n : ℕ} (hi : i < length n) : 2^(1+i) < n := by
  have hp := Nat.log_le_self 2 (n-1)
  unfold length at hi
  have le := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 1+i ≤ Nat.log 2 (n-1))).trans (Nat.pow_log_le_self 2 (by omega : n-1 ≠ 0))
  omega

theorem legal_iff {i n : ℕ} : i < length n ↔ 2^(1+i) < n := by
  refine ⟨legal,fun h => ?_⟩
  have rel := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ))
    (by omega : 2^(1+i) ≤ n-1)
  unfold length;omega

lemma length_range {n X : ℕ} (big : 3 ≤ level X)
    (lo : 2^(2*level X) < n) (hi : n ≤ X) :
    2*level X ≤ length n ∧ length n ≤ 4*level X := by
  refine ⟨Nat.le_log_of_pow_le (by decide) (by omega),?_⟩
  have top := Nat.lt_pow_succ_log_self (by decide : 1 < (8:ℕ)) X
  have t : n-1 < 2^(3*(level X + 1)) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (by omega : n-1 ≤ X) top
  have pt : 0 < (2:ℕ)^(2*level X) := by positivity
  have sm : 2^(length n) ≤ n-1 := Nat.pow_log_le_self 2 (by omega)
  have le := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (sm.trans_lt t)
  omega

lemma unhit_legal {j n B : ℕ} (G : Family) (s : Finset ℕ)
    (hi : length n ≤ 4*j) (no : ¬ largeHit (4*j) B n) :
    ((untouched powers (length n) n s).card:ℝ) ≤
      ((passes G (length n) n).card:ℝ) +
      ((untouched powers (4*j) n s).filter (needed powers G B n)).card := by
  have sub : untouched powers (length n) n s ⊆
      passes G (length n) n ∪
        (untouched powers (4*j) n s).filter (needed powers G B n) := by
    intro i mem
    obtain ⟨rng,miss⟩ := mem_filter.mp mem
    have lt := legal (mem_range.mp rng)
    by_cases ok : ∀ q, Allowed q → G q → ¬Hit q n (1+i)
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨rng,lt,ok⟩))
    push Not at ok
    obtain ⟨q,pr,gq,hit⟩ := ok
    have li := (mem_range.mp rng).trans_le hi
    have bound : q ≤ B := by
      by_contra! gt
      exact no ⟨i,li,lt,q,gt,(Nat.modEq_iff_dvd' lt.le).mp hit⟩
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr li,miss⟩,
      q,bound,pr,gq,hit⟩))
  exact_mod_cast (card_le_card sub).trans (card_union_le ..)

theorem legal_thick {G : Family} {X a n : ℕ} {rho β η : ℝ}
    (bg : a*2^a ≤ level X) (ap : 0 < a) (bp : 0 < β)
    (slack : (1:ℝ)/a + β < 1-rho-η)
    (big : 3 ≤ level X) (lo : 2^(2*level X) < n) (hi : n ≤ X)
    (load : localBound G (length n) (2^level X) n rho)
    (low : ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*η)
    (no : ¬ largeHit (4*level X) (2^level X) n) :
    thick powers G (4*level X) (2^level X) (2^level X) (β/2) n := by
  let j := level X
  obtain ⟨l,h⟩ := length_range big lo hi
  intro s hs sel cheap
  have ok : ∀ q ∈ s, Allowed q := fun q hq => (hs q hq).1
  have le := remain load ok sel cheap
  have card : (a:ℝ)*s.card < (length n:ℝ) := by
    exact_mod_cast (few bg ok cheap).trans_le l
  have loss : (s.card:ℝ) < (length n:ℝ)*(1/(a:ℝ)) := by
    rw [mul_one_div,lt_div_iff₀ (by positivity),mul_comm]
    exact card
  have gap := mul_le_mul_of_nonneg_left slack.le (Nat.cast_nonneg (α:=ℝ) (length n))
  let U := untouched powers (4*j) n s
  let f := needed powers G (2^j) n
  have need : (length n:ℝ)*β < ((U.filter f).card:ℝ) := by
    have cover := unhit_legal G s h no
    change _ ≤ _ + ((U.filter f).card:ℝ) at cover
    linarith
  have ne : U.Nonempty := by
    have pos : 0 < (U.filter f).card := by
      exact_mod_cast ((mul_nonneg (Nat.cast_nonneg _) bp.le).trans_lt need)
    exact (card_pos.mp pos).mono (filter_subset ..)
  have cap : (U.card:ℝ) ≤ 2*length n := by
    exact_mod_cast (show U.card ≤ 2*length n by
      have sz : U.card ≤ 4*j := (card_filter_le ..).trans_eq (card_range _)
      omega)
  refine ⟨ne,?_⟩
  change (U.card:ℝ)*(β/2) ≤ ((U.filter f).card:ℝ)
  linarith [mul_le_mul_of_nonneg_right cap bp.le]

end
end ShiftGap.Rankin
