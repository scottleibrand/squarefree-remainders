import EulerBound

/-! An adaptive upper bound for the exceptional set on any population
whose counts on the final 185-prime patterns are bounded. -/
namespace ShiftGap.Window
open Finset
noncomputable section
open scoped Classical
set_option exponentiation.threshold 1024

def pool (B : ℕ) := (Ioc 0 B).filter Allowed

theorem in_pool {q B : ℕ} : q ∈ pool B ↔ Allowed q ∧ q ≤ B := by
  rw [pool,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.1.pos,h.2⟩,h.1⟩⟩

def Leaves (B : ℕ) (A : Finset ℕ) (C : ℝ) :=
  ∀ s : Finset ℕ, s ⊆ pool B → s.card = 185 → ∀ V ⊆ A, Pattern s V →
    (V.card:ℝ) ≤ C / (modulus s:ℝ)

theorem tree_bound {A : Finset ℕ} {B b : ℕ} {C : ℝ} (nn : 0 ≤ C) (leaf : Leaves B A C)
    (k : ℕ) (s V : Finset ℕ) (sub : V ⊆ A) (pat : Pattern s V)
    (hs : s ⊆ pool B) (rem : s.card + k = 185)
    (fail : ∀ n ∈ V, SmallFailures b 257 B n) :
    (V.card:ℝ) ≤ C / (modulus s:ℝ) * ways (pool B \ s) k := by
  induction k generalizing s V with
  | zero =>
    rw [ways_zero,mul_one]
    exact leaf s hs rem V sub pat
  | succ k ih =>
    by_cases ne : V.Nonempty
    · obtain ⟨n,hn⟩ := ne
      obtain ⟨i,hi,miss⟩ := Fresh.fresh_test (n:=n) b
        (fun q hq => (in_pool.mp (hs hq)).1) (by omega)
      let G := fun q => V.filter (fun m => Hit q m (b+i))
      let S := pool B \ s
      have covered : ∀ m ∈ V, ∃ q ∈ S, m ∈ G q := by
        intro m hm
        obtain ⟨q,bd,ok,hit⟩ := fail m hm i hi
        have fresh : q ∉ s :=
          fun he => miss ⟨q,he,Nat.ModEq.trans hit (pat m hm n hn q he)⟩
        exact ⟨q,mem_sdiff.mpr ⟨in_pool.mpr ⟨ok,bd⟩,fresh⟩,mem_filter.mpr ⟨hm,hit⟩⟩
      have child : ∀ q ∈ S, ((G q).card:ℝ) ≤ C / (modulus s:ℝ) * (wt q * ways (S.erase q) k) := by
        intro q hq
        obtain ⟨ok,fresh⟩ := mem_sdiff.mp hq
        have incl : G q ⊆ V := filter_subset ..
        have hp : Pattern (insert q s) (G q) := by
          intro x hx y hy p h
          rcases mem_insert.mp h with eq|old
          · subst p
            exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hx).2) (mem_filter.mp hy).2
          exact pat x (incl hx) y (incl hy) p old
        have card : (insert q s).card + k = 185 := by rw [card_insert_of_notMem fresh];omega
        apply le_trans (ih _ _ (incl.trans sub) hp (insert_subset ok hs) card
          (fun x hx => fail x (incl hx)))
        unfold S wt
        rw [sdiff_insert,show modulus (insert q s) = q^2*modulus s from prod_insert fresh,
          Nat.cast_mul,Nat.cast_pow]
        exact le_of_eq (by ring)
      exact (coverCard G covered).trans ((sum_le_sum child).trans_eq
        (by rw [← mul_sum,ways_rec]))
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (ways_nn ..)

theorem small_all {A : Finset ℕ} {B b : ℕ} {C : ℝ} (nn : 0 ≤ C) (leaf : Leaves B A C)
    (V : Finset ℕ) (sub : V ⊆ A) (fail : ∀ n ∈ V, SmallFailures b 257 B n) :
    (V.card:ℝ) ≤ C / 10^514 := by
  have h := tree_bound nn leaf 185 ∅ V sub (by simp [Pattern]) (empty_subset _) (by simp) fail
  rw [modulus,prod_empty,Nat.cast_one,div_one,sdiff_empty] at h
  have sm := tiny (B:=B) (S:=pool B) (fun _ hq => in_pool.mp hq)
  exact h.trans ((mul_le_mul_of_nonneg_left sm nn).trans_eq (by ring))

theorem window {A : Finset ℕ} {B X b : ℕ} {C : ℝ} (hb : 0 < b) (hB : 0 < B)
    (nn : 0 ≤ C) (leaf : Leaves B A C)
    (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n) (bad : ∀ n ∈ A, BadBlock b 257 n) :
    (A.card:ℝ) ≤ C / 10^514 + X * (257 / (B:ℝ)) := by
  let S := A.filter (SmallFailures b 257 B)
  let T := A.filter (fun n => ¬SmallFailures b 257 B n)
  have hS : S ⊆ A := filter_subset ..
  have hT : T ⊆ A := filter_subset ..
  have small := small_all (b:=b) nn leaf S hS (fun n hn => (mem_filter.mp hn).2)
  have big := largePart (X:=X) (A:=T) hb hB (fun n hn => hx n (hT hn)) (fun n hn => ho n (hT hn))
    (fun n hn => bad n (hT hn)) (fun n hn => (mem_filter.mp hn).2)
  have c : A.card = S.card + T.card := (card_filter_add_card_filter_not ..).symm
  rw [c,Nat.cast_add]
  push_cast at big
  exact add_le_add small big

theorem bounded_modulus {s : Finset ℕ} {B : ℕ} (hs : s ⊆ pool B) (card : s.card = 185) :
    modulus s ≤ B^370 := by
  calc
    _ ≤ ∏ _q ∈ s, B^2 := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun q hq => Nat.pow_le_pow_left (in_pool.mp (hs hq)).2 _)
    _ = _ := by rw [prod_const,card,← pow_mul]

theorem integer_leaves {A : Finset ℕ} {B X : ℕ}
    (hx : ∀ n ∈ A, n ≤ X) (size : B^370 ≤ X) : Leaves B A (2*X) := by
  intro s hs card V sub pat
  exact classSize (fun _ hq => (in_pool.mp (hs hq)).1) (fun n hn => hx n (sub hn)) pat
    ((bounded_modulus hs card).trans size)

theorem actual_block {n : ℕ} (hn : 2^257 < n) (bad : Fails n) : BadBlock 1 257 n := by
  intro i hi
  have lt := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by omega : 1+i ≤ 257)) hn
  exact ⟨lt,bad _ (by omega) lt⟩

theorem count_failures {X B : ℕ} (hB : 0 < B) (size : B^370 ≤ X)
    (A : Finset ℕ) (hx : ∀ n ∈ A, n ≤ X) (ho : ∀ n ∈ A, Odd n) (bad : ∀ n ∈ A, Fails n) :
    (A.card:ℝ) ≤ (2:ℝ)^257 + 2 * X / 10^514 + X * (257 / (B:ℝ)) := by
  let V := A.filter (fun n => 2^257 < n)
  let I := A.filter (fun n => ¬ 2^257 < n)
  have sub : V ⊆ A := filter_subset ..
  have sm : I ⊆ Ioc 0 (2^257) := by
    intro n hn
    obtain ⟨a,le⟩ := mem_filter.mp hn
    obtain ⟨j,hj⟩ := ho n a
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have init : I.card ≤ 2^257 := by simpa using card_le_card sm
  have hx' := fun n (hn : n ∈ V) => hx n (sub hn)
  have bound := window (b:=1) (by decide) hB (by positivity) (integer_leaves hx' size)
    hx' (fun n hn => ho n (sub hn))
    (fun n hn => actual_block (mem_filter.mp hn).2 (bad n (sub hn)))
  have c : A.card = V.card + I.card := (card_filter_add_card_filter_not ..).symm
  rw [c,Nat.cast_add,add_comm,add_assoc]
  exact add_le_add (by exact_mod_cast init) bound

end
end ShiftGap.Window
