import BranchWeights
import Rotate

/-! Prime-square patterns and signed discrepancies between two samples.
Oddness costs exactly one coprime congruence in the underlying progression. -/
namespace ShiftGap.Branch
open Finset Real
noncomputable section
open scoped Classical

abbrev Assignment := ℕ → ℕ
abbrev Test := ℕ → Prop

def P (s : Finset ℕ) := ∏ q ∈ s, q
def matchesAt (s : Finset ℕ) (a : Assignment) (n : ℕ) : Prop :=
  Odd n ∧ ∀ q ∈ s, Hit q n (a q)
def blocker (s : Finset ℕ) (a : Assignment) (e : ℕ) : Prop :=
  ∃ q ∈ s, e ≡ a q [MOD period q]
def full (s : Finset ℕ) (a : Assignment) := ∀ e, blocker s a e
def valid (B : ℕ) (s : Finset ℕ) := ∀ q ∈ s, Allowed q ∧ q ≤ B
def limited (B : ℕ) (n : ℕ) := ∃ s, valid B s ∧ Covers s n
def GapRule (T B L : ℕ) : Prop :=
  ∀ s, valid B s → P s < T → ∀ a, ¬full s a → ∃ i < L, ¬ blocker s a (1+i)
def limit (u : ℕ) := u^(u^2)

theorem ord_le {q : ℕ} (hq : Allowed q) : period q ≤ q^2 := by
  let _ : NeZero (q^2) := ⟨(Nat.pow_pos hq.1.pos).ne'⟩
  unfold period
  exact orderOf_le_card_univ.trans_eq (ZMod.card _)

theorem mod_eq (s : Finset ℕ) : modulus s = P s ^ 2 := by
  simp only [modulus,P,prod_pow]

theorem pos {s : Finset ℕ} {B : ℕ} (hs : valid B s) : 0 < P s :=
  prod_pos (fun q hq => (hs q hq).1.1.pos)

/-- Every noncover of sufficiently small product misses an exponent in this window. -/
theorem rule {u : ℕ} (hu : 3 ≤ u) (B : ℕ) :
    GapRule (limit u) B (WeightedGap.gap u) := by
  intro s hs h a nc
  unfold full at nc
  push Not at nc
  obtain ⟨t,miss⟩ := nc
  have po : ∀ q ∈ s, 0 < period q := fun q hq => (finOrder (hs q hq).1).orderOf_pos
  have budget : ∏ q ∈ s, period q ≤ u^(2*u^2) := by
    calc
      _ ≤ modulus s := prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun q hq => ord_le (hs q hq).1)
      _ = P s ^ 2 := mod_eq _
      _ ≤ limit u ^ 2 := Nat.pow_le_pow_left h.le _
      _ = _ := by rw [limit,← pow_mul,Nat.mul_comm]
  obtain ⟨i,hi,avoid⟩ := WeightedGap.escape_product 1 (v:=a) (t:=t) hu po
    (fun q hq he => miss ⟨q,hq,he⟩) budget
  exact ⟨i,hi,fun ⟨q,hq,he⟩ => avoid q hq he⟩

theorem blocks_iff {s : Finset ℕ} {a : Assignment} {n B : ℕ}
    (hs : valid B s) (hm : matchesAt s a n) (e : ℕ) :
    Blocks s n e ↔ blocker s a e := by
  constructor
  · rintro ⟨q,hq,h⟩
    exact ⟨q,hq,(periodic (hs q hq).1).mp (Nat.ModEq.trans h (hm.2 q hq).symm)⟩
  rintro ⟨q,hq,h⟩
  exact ⟨q,hq,Nat.ModEq.trans ((periodic (hs q hq).1).mpr h) (hm.2 q hq)⟩

theorem match_step {q e n : ℕ} {s : Finset ℕ} (a : Assignment) (fresh : q ∉ s) :
    matchesAt (insert q s) (Function.update a q e) n ↔ matchesAt s a n ∧ Hit q n e := by
  have eq : ∀ p ∈ s, Function.update a q e p = a p :=
    fun _ hp => Function.update_of_ne (by rintro rfl;contradiction) _ _
  simp only [matchesAt,forall_mem_insert,Function.update_self]
  constructor
  · exact fun h => ⟨⟨h.1,fun p hp => by rw [← eq p hp]; exact h.2.2 p hp⟩,h.2.1⟩
  exact fun h => ⟨h.1.1,h.2,fun p hp => by rw [eq p hp];exact h.1.2 p hp⟩

theorem single_class {s : Finset ℕ} {a : Assignment} {m B : ℕ}
    (hs : valid B s) (hm : matchesAt s a m) (n : ℕ) :
    matchesAt s a n ↔ n ≡ m [MOD 2*(P s)^2] := by
  have two : Nat.Coprime 2 (modulus s) := Nat.Coprime.prod_right
    (fun p hp => (coprime_two (hs p hp).1).pow_right _)
  rw [← mod_eq]
  constructor
  · intro hn
    have h2 : n ≡ m [MOD 2] := (Nat.odd_iff.mp hn.1).trans (Nat.odd_iff.mp hm.1).symm
    have rest := sameClass (s:=s) (fun q hq => (hs q hq).1)
      (fun p hp => (hn.2 p hp).symm.trans (hm.2 p hp))
    exact (Nat.modEq_and_modEq_iff_modEq_mul two).mp ⟨h2,rest⟩
  intro h
  obtain ⟨h2,rest⟩ := (Nat.modEq_and_modEq_iff_modEq_mul two).mpr h
  refine ⟨Nat.odd_iff.mpr (Eq.trans h2 (Nat.odd_iff.mp hm.1)),fun q hq => ?_⟩
  exact Nat.ModEq.trans (hm.2 q hq) (rest.symm.of_dvd (dvd_prod_of_mem (fun p => p^2) hq))

def count (X : ℕ) (F : Test) := ((Ioc 0 X).filter F).card
def freq (X : ℕ) (F : Test) : ℝ := count X F / (X:ℝ)

theorem freq_nn (X : ℕ) (F : Test) : 0 ≤ freq X F := by unfold freq;positivity

theorem freq_mono {X : ℕ} {F G : Test} (h : ∀ n ∈ Ioc 0 X, F n → G n) :
    freq X F ≤ freq X G := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  exact card_le_card (fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,h i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩)

theorem freq_congr {X : ℕ} {F G : Test} (h : ∀ n ∈ Ioc 0 X, F n ↔ G n) :
    freq X F = freq X G := le_antisymm
  (freq_mono (fun n hn => (h n hn).mp)) (freq_mono (fun n hn => (h n hn).mpr))

theorem freq_false (X : ℕ) : freq X (fun _ => False) = 0 := by simp [freq,count]

theorem count_eq {X : ℕ} (F : Test) :
    count X F = ((range X).filter (fun i => F (1+i))).card := by
  symm
  apply card_bij (fun i _ => 1+i)
  · intro i hi
    obtain ⟨h,f⟩ := mem_filter.mp hi
    have := mem_range.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,f⟩
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  intro n hn
  obtain ⟨h,f⟩ := mem_filter.mp hn
  have := mem_Ioc.mp h
  exact ⟨n-1,mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [show 1+(n-1)=n by omega]⟩,by omega⟩

theorem freq_class {s : Finset ℕ} {a : Assignment} {m B X : ℕ}
    (hs : valid B s) (hm : matchesAt s a m) (hX : 0 < X) :
    |freq X (matchesAt s a) - 1/(2*(P s:ℝ)^2)| ≤ 1/(X:ℝ) := by
  have pd := pos hs
  have ht : 0 < 2*(P s)^2 := by positivity
  have c : count X (matchesAt s a) = (WeightedGap.ap 1 X (2*(P s)^2) m).card := by
    rw [count_eq]
    simp only [WeightedGap.ap,single_class hs hm]
  obtain ⟨lo,hi⟩ := WeightedGap.apBounds 1 X (2*(P s)^2) m ht
  push_cast at lo hi
  have h0 : 0 < (X:ℝ) := by positivity
  rw [freq,c,le_div_iff₀ h0,← abs_of_pos h0,← abs_mul,abs_of_pos h0,
    sub_mul,div_mul_cancel₀ _ h0.ne',one_div,inv_mul_eq_div,abs_le]
  constructor <;> linarith

end
end ShiftGap.Branch
