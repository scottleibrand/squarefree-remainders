import Model
import Gaps
import Mathlib.Tactic.Tauto
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

namespace ShiftGap.Fresh
open ShiftCertificates Finset
open scoped Classical

def rare : Finset ℕ := {3,5,7,11,13,17,23,31}

def space (q : ℕ) :=
  if q=3 then 6 else if q=5 then 20 else if q=7 then 21 else if q=11 then 110 else
  if q=13 then 156 else if q=17 then 136 else if q=23 then 253 else if q=31 then 155 else 66

def extra (q : ℕ) := 65 / space q

theorem positive (q : ℕ) : 0 < space q := by unfold space;split_ifs <;> decide

theorem term_rule {q r j d : ℕ} (hp : Nat.Prime r) (hq : q.Prime)
    (eq : space r = j) (hd : q ∣ term d r j) : space q ∣ d := by
  unfold term at hd
  split at hd
  next h =>
    have e := (hp.dvd_iff_eq hq.ne_one).mp hd
    rwa [← e,eq]
  exact (hq.not_dvd_one hd).elim

theorem eligible_rule {q d : ℕ} (hq : q.Prime) (hd : q ∣ eligible d) : space q ∣ d := by
  simp only [eligible,hq.dvd_mul] at hd
  rcases hd with (((((((h|h)|h)|h)|h)|h)|h)|h) <;>
    exact term_rule (by decide) hq (by decide) h

theorem distance {q n b i j : ℕ} (hq : Allowed q) (lo : i < j) (hi : j < 66)
    (hi1 : Hit q n (b+i)) (hi2 : Hit q n (b+j)) :
    space q ∣ j-i := by
  have red : b+i ≡ b+j [MOD period q] :=
    (periodic hq).mp (Nat.ModEq.trans hi1 (Nat.ModEq.symm hi2))
  have he : 0 ≡ j-i [MOD period q] := Nat.ModEq.add_left_cancel' (b+i)
    (by rw [Nat.add_zero,show b+i+(j-i)=b+j by omega];exact red)
  have h : 1 ≡ 2^(j-i) [MOD q^2] := by simpa only [pow_zero] using (periodic hq).mpr he
  have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp h
  exact eligible_rule hq.1 (checked65 (by omega : 1 ≤ j-i) (by omega) q hq.1 div)

theorem extra_zero {q : ℕ} (h : q ∉ rare) : extra q = 0 := by
  simp only [rare,mem_insert,mem_singleton] at h
  have eq : space q = 66 := by unfold space;split_ifs <;> tauto
  rw [extra,eq]


end ShiftGap.Fresh

namespace SquareCost
open Finset ShiftGap ShiftGap.Fresh
open scoped Classical
noncomputable section
variable {L q : ℕ}

-- Bound the number of covered positions by spacing consecutive hits.
def window (L b n q : ℕ) := (range L).filter (fun i => Hit q n (b+i))
def bonus (L q : ℕ) := (L-1) / space q

lemma cap (len : L ≤ 66) (hq : Allowed q) (b n : ℕ) :
    (window L b n q).card ≤ 1 + bonus L q := by
  let d := space q
  have gap {i j : ℕ} (hi : i ∈ window L b n q) (hj : j ∈ window L b n q)
      (lt : i < j) : i/d < j/d := by
    have lim := mem_range.mp (mem_filter.mp hj).1
    have div := distance hq lt (show j < 66 by omega) (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have le : d ≤ j-i := Nat.le_of_dvd (by omega) div
    have lo := Nat.div_mul_le_self i d
    have up : j < j/d*d+d := Nat.lt_div_mul_add (a:=j) (positive q)
    by_contra! bad
    have := Nat.mul_le_mul_right d bad
    omega
  have hc : (window L b n q).card ≤ (range (bonus L q+1)).card := by
    apply card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      have lt := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ (L-1))))
    intro i hi j hj same
    change i/d = j/d at same
    rcases lt_trichotomy i j with h|h|h
    · exact ((gap hi hj h).ne same).elim
    · exact h
    exact ((gap hj hi h).ne same.symm).elim
  rwa [card_range,Nat.add_comm] at hc

lemma total (len : L ≤ 66) (s : Finset ℕ) : ∑ q ∈ s, bonus L q ≤ ∑ q ∈ rare, bonus L q := by
  calc
    _ = ∑ q ∈ s ∩ rare, bonus L q := by
      symm
      apply sum_subset inter_subset_left
      intro p hp out
      have eq := extra_zero (q:=p) (fun mem => out (mem_inter.mpr ⟨hp,mem⟩))
      exact Nat.eq_zero_of_le_zero ((Nat.div_le_div_right (by omega : (L-1) ≤ 65)).trans_eq eq)
    _ ≤ ∑ q ∈ rare, bonus L q := sum_le_sum_of_subset inter_subset_right


def allowance (L : ℕ) := (L-1)/6 + (L-1)/20 + (L-1)/21 + (L-1)/110 +
  (L-1)/156 + (L-1)/136 + (L-1)/253 + (L-1)/155

lemma sumBonus (L : ℕ) : ∑ p ∈ Fresh.rare, bonus L p = allowance L := by
  simp [Fresh.rare,bonus,Fresh.space,allowance,add_assoc]


theorem capacity {s : Finset ℕ} {n : ℕ} (len : L ≤ 66)
    (good : ∀ p ∈ s, Allowed p) (cov : covers s n L) :
    L ≤ s.card + allowance L := by
  have sub : range L ⊆ s.biUnion (window L 1 n) := by
    intro i hi
    have := mem_range.mp hi
    obtain ⟨p,m,h⟩ := cov (1+i) (mem_Icc.mpr ⟨by omega, by omega⟩)
    exact mem_biUnion.mpr ⟨p,m,mem_filter.mpr ⟨hi,h⟩⟩
  have a := (card_le_card sub).trans card_biUnion_le
  rw [card_range] at a
  have b := sum_le_sum (s:=s) (fun p hp => cap len (good p hp) 1 n)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  have c := total len s
  rw [sumBonus] at c
  omega

def mark (p n j : ℕ) : Bool := 2^j % (p^2) == n % (p^2)
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000
lemma collide : ∀ n < 1225, ((range 64).filter fun i =>
    mark 5 n (1+i) || mark 7 n (1+i)).card ≤ 7 := by
  decide +kernel

variable {n : ℕ} {s : Finset ℕ}

theorem need49 (good : ∀ p ∈ s, Allowed p) (cov : covers s n 64) : 49 ≤ s.card := by
  let w := window 64 1 n
  have bound (u : Finset ℕ) (sub : u ⊆ s) :
      (u.biUnion w).card ≤ u.card + ∑ p ∈ u, bonus 64 p := by
    apply card_biUnion_le.trans
    simpa [sum_add_distrib,w] using sum_le_sum (s:=u) (fun p hp =>
      cap (by decide : 64 ≤ 66) (good p (sub hp)) 1 n)
  have low : 64 ≤ (s.biUnion w).card := by
    have sub : range 64 ⊆ s.biUnion w := by
      intro i hi
      obtain ⟨p,m,h⟩ := cov (1+i) (mem_Icc.mpr ⟨by omega,by have := mem_range.mp hi;omega⟩)
      exact mem_biUnion.mpr ⟨p,m,mem_filter.mpr ⟨hi,h⟩⟩
    simpa using card_le_card sub
  have missing (p : ℕ) (e : bonus 64 p = 3) (a : p ∉ s) : 49 ≤ s.card := by
    have x := total (by decide : 64 ≤ 66) (insert p s)
    rw [sum_insert a,e,sumBonus] at x
    change 3 + _ ≤ 16 at x
    have := bound s (by exact Subset.rfl)
    omega
  by_cases f : 5 ∈ s
  case neg => exact missing 5 rfl f
  by_cases g : 7 ∈ s
  case neg => exact missing 7 rfl g
  let T := s \ {5,7}
  have a := total (by decide : 64 ≤ 66) s
  rw [sumBonus] at a
  change _ ≤ 16 at a
  have b : ({5,7} : Finset ℕ) ⊆ s := by
    intro p hp
    simp at hp
    rcases hp with rfl|rfl <;> assumption
  have eq : s = T ∪ {5,7} := (sdiff_union_of_subset b).symm
  have sum : ∑ p ∈ T, bonus 64 p ≤ 10 := by
    rw [eq,sum_union (by exact sdiff_disjoint),sum_pair (by decide : (5:ℕ) ≠ 7)] at a
    change _ + (3+3) ≤ 16 at a
    omega
  have sz : T.card = s.card - 2 := by unfold T; rw [card_sdiff_of_subset b];rfl
  have small : (({5,7} : Finset ℕ).biUnion w).card ≤ 7 := by
    apply le_trans _ (collide (n%1225) (Nat.mod_lt _ (by decide)))
    apply card_le_card
    intro i hi
    obtain ⟨p,m,h⟩ := mem_biUnion.mp hi
    obtain ⟨l,r⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨l,?_⟩
    simp only [Bool.or_eq_true,mark,beq_iff_eq,
      Nat.mod_mod_of_dvd n (by decide : 5^2 ∣ 1225),Nat.mod_mod_of_dvd n (by decide : 7^2 ∣ 1225)]
    simp at m
    rcases m with rfl|rfl
    · exact .inl r
    exact .inr r
  rw [eq,union_biUnion] at low
  have u := card_union_le (T.biUnion w) (({5,7} : Finset ℕ).biUnion w)
  have v := bound T (sdiff_subset ..)
  omega


#print axioms need49
#print axioms capacity
end
end SquareCost
