import CertRows
import BranchPattern

/-! Repeated blockers of a 257-exponent interval. A fully blocked window
requires 185 or more distinct odd primes, independent of the starting point. -/
namespace ShiftGap.Fresh
open ShiftCertificates Finset
open scoped Classical

def rare : Finset ℕ := {3,5,7,11,13,17,23,31}

def space (q : ℕ) :=
  if q=3 then 6 else if q=5 then 20 else if q=7 then 21 else if q=11 then 110 else
  if q=13 then 156 else if q=17 then 136 else if q=23 then 253 else if q=31 then 155 else 257

def extra (q : ℕ) := 256 / space q

noncomputable def hits (b n q : ℕ) := (range 257).filter (fun i => Hit q n (b+i))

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

theorem distance {q n b i j : ℕ} (hq : Allowed q) (lo : i < j) (hi : j < 257)
    (hi1 : Hit q n (b+i)) (hi2 : Hit q n (b+j)) :
    space q ∣ j-i := by
  have red : b+i ≡ b+j [MOD period q] :=
    (periodic hq).mp (Nat.ModEq.trans hi1 (Nat.ModEq.symm hi2))
  have he : 0 ≡ j-i [MOD period q] := Nat.ModEq.add_left_cancel' (b+i)
    (by rw [Nat.add_zero,show b+i+(j-i)=b+j by omega];exact red)
  have h : 1 ≡ 2^(j-i) [MOD q^2] := by simpa only [pow_zero] using (periodic hq).mpr he
  have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp h
  exact eligible_rule hq.1 (checked256 (by omega : 1 ≤ j-i) (by omega) q hq.1 div)

theorem hit_cap {q : ℕ} (hq : Allowed q) (b n : ℕ) :
    (hits b n q).card ≤ 1 + extra q := by
  let d := space q
  have sep {i j : ℕ} (hi : i ∈ hits b n q) (hj : j ∈ hits b n q) (lt : i < j) :
      i/d < j/d := by
    have h := distance hq lt (mem_range.mp (mem_filter.mp hj).1)
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
    have le : d ≤ j-i := Nat.le_of_dvd (by omega) h
    have lo := Nat.div_mul_le_self i d
    have up := Nat.lt_div_mul_add (a:=j) (positive q)
    change j < j/d*d+d at up
    by_contra! bad
    have := Nat.mul_le_mul_right d bad
    omega
  have hc : (hits b n q).card ≤ (range (extra q+1)).card := by
    apply card_le_card_of_injOn (fun i => i/d)
    · intro i hi
      have lt := mem_range.mp (mem_filter.mp hi).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i ≤ 256)))
    intro i hi j hj he
    change i/d=j/d at he
    rcases lt_trichotomy i j with h|h|h
    · exact (ne_of_lt (sep hi hj h) he).elim
    · exact h
    exact (ne_of_lt (sep hj hi h) he.symm).elim
  rwa [card_range,Nat.add_comm] at hc

theorem extra_zero {q : ℕ} (h : q ∉ rare) : extra q = 0 := by
  simp only [rare,mem_insert,mem_singleton] at h
  have eq : space q = 257 := by unfold space;split_ifs <;> tauto
  rw [extra,eq]

theorem total_extra (s : Finset ℕ) : ∑ q ∈ s, extra q ≤ 72 := by
  calc
    _ = ∑ q ∈ s ∩ rare, extra q := by
      symm
      exact sum_subset inter_subset_left (fun q hq out =>
        extra_zero (fun mem => out (mem_inter.mpr ⟨hq,mem⟩)))
    _ ≤ ∑ q ∈ rare, extra q := sum_le_sum_of_subset inter_subset_right
    _ = 72 := by norm_num [rare,extra,space]

theorem full_length {s : Finset ℕ} {b n : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (cover : ∀ i < 257, Blocks s n (b+i)) : 185 ≤ s.card := by
  have sub : range 257 ⊆ s.biUnion (hits b n) := by
    intro i hi
    obtain ⟨q,hq,h⟩ := cover i (mem_range.mp hi)
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hi,h⟩⟩
  have le : (range 257).card ≤ s.card + 72 := by
    calc
      _ ≤ ∑ q ∈ s, (hits b n q).card := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ q ∈ s, (1+extra q) := sum_le_sum (fun q hq => hit_cap (hs q hq) b n)
      _ ≤ _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one];gcongr;exact total_extra s
  rw [card_range] at le
  omega

theorem fresh_test {s : Finset ℕ} {n : ℕ} (b : ℕ) (hs : ∀ q ∈ s, Allowed q)
    (small : s.card < 185) : ∃ i < 257, ¬ Blocks s n (b+i) := by
  by_contra! cov
  exact not_le_of_gt small (full_length hs cov)

theorem cover_min {s : Finset ℕ} {n : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (cov : Covers s n) : 185 ≤ s.card :=
  full_length (b:=0) (n:=n) hs (fun i _ => cov (0+i))

theorem many_ordinary {s : Finset ℕ} {b n : ℕ} (hs : ∀ q ∈ s, Allowed q)
    (cover : ∀ i < 257, Blocks s n (b+i)) : 177 ≤ (s \ rare).card := by
  have le := full_length hs cover
  have e := card_sdiff_add_card_inter s rare
  have k : (s ∩ rare).card ≤ 8 :=
    (card_le_card inter_subset_right).trans (by decide : rare.card ≤ 8)
  omega

end ShiftGap.Fresh
