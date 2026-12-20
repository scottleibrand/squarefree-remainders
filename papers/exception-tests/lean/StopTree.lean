import Rankin
import ExceptionBound

/-! A general finite upper bound for shifted square-divisibility tests.
The number and spacing of the shifts are unrestricted. Stop the adaptive
tree when the product of distinct primes first reaches T. -/
namespace ShiftGap.Rankin
open Finset Real Branch
noncomputable section
open scoped Classical

abbrev Shifts := ℕ → ℕ
def obstructs (v : Shifts) (n q i : ℕ) := v i ≡ n [MOD q^2]
def cheap (v : Shifts) (L T n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ q ∈ s, Allowed q) ∧ P s < T ∧
    ∀ i < L, ∃ q ∈ s, obstructs v n q i
def bounded (v : Shifts) (L B n : ℕ) : Prop :=
  ∀ i < L, ∃ q ≤ B, Allowed q ∧ obstructs v n q i

def price (X B T : ℕ) (ε : ℝ) := ((X:ℝ)/T + B*T) * ((B:ℝ)*T)^ε

theorem one_class {X : ℕ} {s A : Finset ℕ}
    (hs : ∀ q ∈ s, Allowed q) (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X) :
    (A.card:ℝ) ≤ X/(P s:ℝ)^2 + 1 := by
  let Q := modulus s
  have hi : A.card ≤ (range (X/Q+1)).card := by
    apply card_le_card_of_injOn (fun n => n/Q)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hx n hn)))
    intro n hn m hm he
    have eq : n % Q = m % Q := sameClass hs (pat _ hn _ hm)
    change n/Q=m/Q at he
    calc
      n = n % Q + Q * (n/Q) := (Nat.mod_add_div ..).symm
      _ = m % Q + Q * (m/Q) := by rw [eq,he]
      _ = m := Nat.mod_add_div ..
  rw [card_range] at hi
  calc
    _ ≤ ((X/Q+1 : ℕ) : ℝ) := by exact_mod_cast hi
    _ ≤ (X:ℝ)/Q+1 := by push_cast; exact add_le_add_left Nat.cast_div_le _
    _ = _ := by dsimp [Q];rw [mod_eq,Nat.cast_pow]

theorem paid {X B T d : ℕ} {ε : ℝ} (he : 0 ≤ ε)
    (ht : 0 < T) (lo : T ≤ d) (hi : d ≤ B*T) :
    X/(d:ℝ)^2 + 1 ≤ price X B T ε * w (1+ε) d := by
  have tp : 0 < (T:ℝ) := by exact_mod_cast ht
  have low : (T:ℝ) ≤ d := by exact_mod_cast lo
  have dp := tp.trans_le low
  have up : (d:ℝ) ≤ (B:ℝ)*T := by exact_mod_cast hi
  have xp : (X:ℝ)/d ≤ (X:ℝ)/T := by gcongr
  rw [price,w,mul_one_div,le_div_iff₀ (by positivity),rpow_add dp,rpow_one,← mul_assoc]
  rw [show ((X:ℝ)/d^2+1)*d = (X:ℝ)/d+d by field_simp]
  exact mul_le_mul (add_le_add xp up) (rpow_le_rpow dp.le up he)
    (by positivity) (by positivity)

theorem test {v : Shifts} {L B T : ℕ} {s A : Finset ℕ}
    (ha : A.Nonempty) (hs : valid B s) (low : P s < T) (pat : Pattern s A)
    (hard : ∀ n ∈ A, ¬ cheap v L T n) :
    ∃ i < L, ∀ n ∈ A, ∀ q ∈ s, ¬ obstructs v n q i := by
  obtain ⟨m,hm⟩ := ha
  by_contra! bad
  refine hard m hm ⟨s,fun q hq => (hs q hq).1,low,fun i hi => ?_⟩
  obtain ⟨n,hn,q,hq,h⟩ := bad i hi
  exact ⟨q,hq,Nat.ModEq.trans h (pat n hn m hm q hq)⟩

theorem tree {v : Shifts} {X L B T : ℕ} {F : Finset ℕ} {ε : ℝ}
    (he : 0 ≤ ε) (ok : good F (1+ε)) (ht : 0 < T)
    (s A : Finset ℕ) (hs : valid B s) (lim : P s ≤ B*T)
    (pat : Pattern s A) (hx : ∀ n ∈ A, n ≤ X)
    (hard : ∀ n ∈ A, ¬ cheap v L T n) (fail : ∀ n ∈ A, bounded v L B n) :
    (A.card:ℝ) ≤ price X B T ε * bill F (1+ε) s := by
  have p0 : 0 ≤ price X B T ε := by unfold price;positivity
  by_cases lo : T ≤ P s
  · apply (one_class (fun q hq => (hs q hq).1) pat hx).trans
    apply (paid he ht lo lim).trans
    apply mul_le_mul_of_nonneg_left _ p0
    exact le_mul_of_one_le_right (by unfold w;positivity) (fund_one ..)
  have small : P s < T := lt_of_not_ge lo
  by_cases ha : A.Nonempty
  · obtain ⟨i,hi,miss⟩ := test ha hs small pat hard
    let S := (Ioc 0 B).filter (fun q => Allowed q ∧ q ∉ s)
    let V := fun q => A.filter (fun n => obstructs v n q i)
    have cov : ∀ n ∈ A, ∃ q ∈ S, n ∈ V q := by
      intro n hn
      obtain ⟨q,b,qr,hit⟩ := fail n hn i hi
      exact ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨qr.1.pos,b⟩,qr,
        fun mem => miss n hn q mem hit⟩,mem_filter.mpr ⟨hn,hit⟩⟩
    have child (q : ℕ) (hq : q ∈ S) :
        ((V q).card:ℝ) ≤ price X B T ε * bill F (1+ε) (insert q s) := by
      obtain ⟨mem,pr,fresh⟩ := mem_filter.mp hq
      have b := (mem_Ioc.mp mem).2
      have eq : P (insert q s) = q * P s := prod_insert fresh
      have up : P (insert q s) ≤ B*T := by rw [eq];exact Nat.mul_le_mul b small.le
      have gr : P s < P (insert q s) := by
        rw [eq];exact lt_mul_of_one_lt_left (pos hs) pr.1.one_lt
      have ht' : valid B (insert q s) := by
        intro p hp
        rcases mem_insert.mp hp with heq|old
        · exact heq ▸ (show Allowed q ∧ q ≤ B from ⟨pr,b⟩)
        exact hs p old
      have sub : V q ⊆ A := filter_subset ..
      have np : Pattern (insert q s) (V q) := by
        intro n hn m hm p hp
        rcases mem_insert.mp hp with eqp|old
        · subst p
          exact Nat.ModEq.trans (Nat.ModEq.symm (mem_filter.mp hn).2) (mem_filter.mp hm).2
        exact pat n (sub hn) m (sub hm) p old
      exact tree he ok ht _ _ ht' up np (fun n hn => hx n (sub hn))
        (fun n hn => hard n (sub hn)) (fun n hn => fail n (sub hn))
    calc
      _ ≤ ∑ q ∈ S, ((V q).card:ℝ) := coverCard V cov
      _ ≤ ∑ q ∈ S, price X B T ε * bill F (1+ε) (insert q s) := sum_le_sum child
      _ ≤ _ := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left (conservation ok _) p0
        intro q hq
        obtain ⟨_,pr,fresh⟩ := mem_filter.mp hq
        exact ⟨pr.1.pos,fresh⟩
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
  exact mul_nonneg p0 (bill_nn ..)
termination_by T - P s
decreasing_by omega

end
end ShiftGap.Rankin
