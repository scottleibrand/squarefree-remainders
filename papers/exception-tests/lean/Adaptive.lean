import Counting
import Reciprocal

/-! Adaptive exception counting. Exact finite theorem, without a no-cover conjecture. -/
namespace ShiftGap
open Finset
noncomputable section

def SmallFailures (b L B n : ℕ) : Prop :=
  ∀ i < L, ∃ q ≤ B, Allowed q ∧ Hit q n (b+i)

theorem grow {s : Finset ℕ} {q B k X : ℕ} (hq : q ∉ s) (hb : q ≤ B)
    (size : modulus s * (B^2)^(k+1) ≤ X) :
    modulus (insert q s) * (B^2)^k ≤ X := by
  unfold modulus at *
  rw [prod_insert hq]
  apply le_trans _ size
  rw [pow_succ (B^2) k]
  calc
    _ ≤ B^2 * (∏ q ∈ s, q^2) * (B^2)^k := by gcongr
    _ = _ := by ring

/-- In a single residue pattern the next missed test works for the whole
population. No extra union over the L possible tests is needed. -/
theorem nextTest {s A : Finset ℕ} {R b L : ℕ}
    (ha : A.Nonempty) (hs : ∀ q ∈ s, Allowed q)
    (pat : Pattern s A) (noc : ∀ n ∈ A, NoSmallCover R n)
    (hr : s.card < R) (hl : 2^(R-1) ≤ L) :
    ∃ i < L, ∀ n ∈ A, ¬ Blocks s n (b+i) := by
  obtain ⟨n,hn⟩ := ha
  obtain ⟨i,hi,miss⟩ := escape b hs (noc n hn s hs hr)
  refine ⟨i, lt_of_lt_of_le hi ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show s.card ≤ R-1 by omega)).trans hl),?_⟩
  intro m hm blk
  obtain ⟨q,hq,hit⟩ := blk
  exact miss ⟨q,hq,Nat.ModEq.trans hit (pat m hm n hn q hq)⟩

def Need (R b L n : ℕ) : Prop :=
  ∀ t : Finset ℕ, (∀ q ∈ t, Allowed q) → t.card < R →
    ∃ i < L, ¬ Blocks t n (b+i)

theorem guidedTree {R b L B X y : ℕ} (hy : 0 < y)
    (k : ℕ) (s A : Finset ℕ) (hs : ∀ q ∈ s, Allowed q)
    (depth : s.card + k = R) (size : modulus s * (B^2)^k ≤ X)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (noc : ∀ n ∈ A, Need R b L n) (fail : ∀ n ∈ A, SmallFailures b L B n) :
    (A.card : ℝ) ≤ (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k := by
  classical
  induction k generalizing s A with
  | zero =>
    simp only [pow_zero,mul_one] at size ⊢
    exact (classSize hs hx pat size).trans (le_mul_of_one_le_right (by positivity)
      (budget_one y s))
  | succ k ih =>
    have hbudget := zero_le_one.trans (budget_one y s)
    by_cases ha : A.Nonempty
    · obtain ⟨a,ah⟩ := ha
      obtain ⟨i,hi,free⟩ := noc a ah s hs (by omega)
      have miss (n : ℕ) (hn : n ∈ A) : ¬Blocks s n (b+i) := by
        rintro ⟨q,hq,hit⟩
        exact free ⟨q,hq,Nat.ModEq.trans hit (pat n hn a ah q hq)⟩
      let S := (Ioc 0 B).filter (fun q => Allowed q ∧ q ∉ s)
      let F := fun q => A.filter (fun n => Hit q n (b+i))
      have cover : ∀ n ∈ A, ∃ q ∈ S, n ∈ F q := by
        intro n hn
        obtain ⟨q,hb,ok,hit⟩ := fail n hn i hi
        exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ok.1.pos,hb⟩,ok,
          fun he => miss n hn ⟨q,he,hit⟩⟩,mem_filter.mpr ⟨hn,hit⟩⟩
      let C : ℝ := (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k
      have step : ∀ q ∈ S, ((F q).card : ℝ) ≤ C * clipped y q := by
        intro q hq
        obtain ⟨hb,ok,fresh⟩ := mem_filter.mp hq
        have sub : F q ⊆ A := filter_subset ..
        have newpat : Pattern (insert q s) (F q) := by
          intro n hn m hm p hp
          rcases mem_insert.mp hp with eq|old
          · subst p
            exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hn).2) (mem_filter.mp hm).2
          · exact pat n (sub hn) m (sub hm) p old
        have valid : ∀ p ∈ insert q s, Allowed p := by
          intro p hp
          rcases mem_insert.mp hp with eq|old
          · exact eq ▸ ok
          · exact hs p old
        have hi' := ih _ _ valid (by rw [card_insert_of_notMem fresh]; omega)
          (grow fresh (mem_Ioc.mp hb).2 size) newpat
          (fun n hn => hx n (sub hn)) (fun n hn => noc n (sub hn)) (fun n hn => fail n (sub hn))
        apply hi'.trans_eq
        change _ = (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k * clipped y q
        rw [show modulus (insert q s) = q^2 * modulus s from prod_insert fresh,
          Nat.cast_mul, Nat.cast_pow]
        have hs' := spend (y:=y) ok.1.pos fresh
        calc
          _ = (2 * X / (modulus s : ℝ)) * (wt q * budget y (insert q s)) * (2 / (y:ℝ))^k := by
            unfold wt
            ring
          _ = _ := by rw [hs']; ring
      calc
        _ ≤ ∑ q ∈ S, ((F q).card : ℝ) := coverCard F cover
        _ ≤ ∑ q ∈ S, C * clipped y q := sum_le_sum step
        _ = C * ∑ q ∈ S, clipped y q := (mul_sum ..).symm
        _ ≤ C * (2 / (y:ℝ)) := by
          apply mul_le_mul_of_nonneg_left (clipped_sum y B hy (filter_subset ..))
          unfold C
          positivity
        _ = _ := by unfold C; ring
    · rw [not_nonempty_iff_eq_empty.mp ha, card_empty, Nat.cast_zero]
      positivity

theorem smallTree {R b L B X y : ℕ} (hy : 0 < y) (hl : 2^(R-1) ≤ L)
    (k : ℕ) (s A : Finset ℕ) (hs : ∀ q ∈ s, Allowed q)
    (depth : s.card + k = R) (size : modulus s * (B^2)^k ≤ X)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (noc : ∀ n ∈ A, NoSmallCover R n) (fail : ∀ n ∈ A, SmallFailures b L B n) :
    (A.card : ℝ) ≤ (2 * X / (modulus s : ℝ)) * budget y s * (2 / (y:ℝ))^k := by
  refine guidedTree hy k s A hs depth size pat hx ?_ fail
  intro n hn t ht small
  obtain ⟨i,hi,miss⟩ := escape b ht (noc n hn t ht small)
  exact ⟨i,hi.trans_le ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show t.card ≤ R-1 by omega)).trans hl),miss⟩

end
end ShiftGap
