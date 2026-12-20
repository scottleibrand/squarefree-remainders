import ManyPowers

/-! The infimum of the fraction of exponents left uncovered by finitely
many prime squares. Representatives n are allowed to be arbitrary here. -/
namespace ShiftGap.Envelope
open Finset Real Rankin Filter
noncomputable section
open scoped Classical

abbrev Good (s : Finset ℕ) := ∀ q ∈ s, Allowed q
def cycle (s : Finset ℕ) := ∏ q ∈ s, period q
abbrev left (s : Finset ℕ) (n L : ℕ) := untouched powers L n s
def count (s : Finset ℕ) (n L : ℕ) := (left s n L).card

def fraction (s : Finset ℕ) (n : ℕ) : ℝ := count s n (cycle s) / (cycle s:ℝ)
def values := {a : ℝ | ∃ (s : Finset ℕ) (n : ℕ), Good s ∧ a = fraction s n}
def θ : ℝ := sInf values

variable {s : Finset ℕ}

lemma cycle_pos (hs : Good s) : 0 < cycle s :=
  prod_pos (fun q hq => (finOrder (hs q hq)).orderOf_pos)

lemma left_mem {n L i : ℕ} :
    i ∈ left s n L ↔ i < L ∧ ∀ q ∈ s, ¬ Hit q n (1+i) := by
  rw [left,untouched,mem_filter,mem_range]
  rfl

lemma count_le (s : Finset ℕ) (n L : ℕ) : count s n L ≤ L :=
  (card_filter_le ..).trans_eq (card_range L)

lemma mono (s : Finset ℕ) (n : ℕ) {L M : ℕ} (h : L ≤ M) :
    count s n L ≤ count s n M :=
  card_le_card (fun _ hq => left_mem.mpr ⟨(left_mem.mp hq).1.trans_le h,(left_mem.mp hq).2⟩)

lemma frac_nn (s : Finset ℕ) (n : ℕ) : 0 ≤ fraction s n := by unfold fraction;positivity

lemma frac_le (hs : Good s) (n : ℕ) : fraction s n ≤ 1 :=
  (div_le_one (by exact_mod_cast cycle_pos hs : 0 < (cycle s:ℝ))).mpr (by exact_mod_cast count_le ..)

lemma values_nonempty : values.Nonempty := ⟨_,∅,0,by simp [Good],rfl⟩
lemma below : (0:ℝ) ∈ lowerBounds values := by
  rintro _ ⟨s,n,_,rfl⟩
  exact frac_nn ..

theorem nonneg : 0 ≤ θ := le_csInf values_nonempty below

theorem lower (hs : Good s) (n : ℕ) : θ ≤ fraction s n :=
  csInf_le ⟨_,below⟩ ⟨s,n,hs,rfl⟩

theorem upper : θ ≤ 1 :=
  (lower (s:=∅) (by simp [Good]) 0).trans (frac_le (by simp [Good]) _)

theorem choose {x : ℝ} (h : θ < x) : ∃ s n, Good s ∧ fraction s n < x := by
  obtain ⟨_,⟨s,n,ok,rfl⟩,lt⟩ := exists_lt_of_csInf_lt values_nonempty h
  exact ⟨s,n,ok,lt⟩

lemma same {m n e q : ℕ} (he : m ≡ n [MOD q^2]) :
    Hit q m e ↔ Hit q n e :=
  ⟨fun h => Nat.ModEq.trans h he,fun h => Nat.ModEq.trans h he.symm⟩

theorem same_left {m n : ℕ} (he : m ≡ n [MOD modulus s]) (L : ℕ) :
    left s m L = left s n L := by
  ext i
  rw [left_mem,left_mem]
  have eq (q : ℕ) (hq : q ∈ s) : Hit q m (1+i) ↔ Hit q n (1+i) :=
    same (he.of_dvd (dvd_prod_of_mem (fun q => q^2) hq))
  exact and_congr Iff.rfl (forall_congr' (fun q => forall_congr' (fun hq => not_congr (eq q hq))))

lemma shifted (hs : Good s) (n i : ℕ) (q : ℕ) (hq : q ∈ s) :
    Hit q n (1+(cycle s+i)) ↔ Hit q n (1+i) := by
  have h : 0 ≡ cycle s [MOD period q] :=
    (Nat.modEq_iff_dvd' (Nat.zero_le _)).mpr (by
      rw [Nat.sub_zero];exact dvd_prod_of_mem period hq)
  have k := (h.add_right i).add_left 1
  rw [zero_add] at k
  have hit := (periodic (hs q hq)).mpr k
  exact ⟨fun a => Nat.ModEq.trans hit a,fun a => Nat.ModEq.trans hit.symm a⟩

lemma count_add (hs : Good s) (n L : ℕ) :
    count s n (cycle s + L) = count s n (cycle s) + count s n L := by
  let test := fun i => ∀ q ∈ s, ¬ Hit q n (1+i)
  have eq (k : ℕ) : count s n k = ∑ i ∈ range k, if test i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  rw [eq,sum_range_add,eq,eq]
  congr 1
  apply sum_congr rfl
  intro i _
  have ok : test (cycle s+i) ↔ test i :=
    forall_congr' (fun q => forall_congr' (fun hq => not_congr (shifted hs n i q hq)))
  simp only [ok]

theorem count_mul (hs : Good s) (n k : ℕ) :
    count s n (k * cycle s) = k * count s n (cycle s) := by
  induction k with
  | zero => simp [count,left,untouched]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,count_add hs,ih,Nat.succ_mul,Nat.add_comm]

theorem whole (hs : Good s) (n k : ℕ) :
    (count s n (k * cycle s):ℝ) = (k*cycle s:ℕ)*fraction s n := by
  rw [count_mul hs,fraction,Nat.cast_mul,Nat.cast_mul]
  have pos := cycle_pos hs
  field_simp

theorem interval (hs : Good s) (n L : ℕ) :
    L * fraction s n ≤ (count s n L:ℝ) + cycle s ∧
    (count s n L:ℝ) ≤ L * fraction s n + cycle s := by
  let k := L/cycle s
  have small : k*cycle s ≤ L := Nat.div_mul_le_self ..
  have big : L ≤ (k+1)*cycle s := by rw [Nat.succ_mul];exact (Nat.lt_div_mul_add (cycle_pos hs)).le
  have low : (count s n (k*cycle s):ℝ) ≤ count s n L := Nat.cast_le.mpr (mono _ _ small)
  have hi : (count s n L:ℝ) ≤ count s n ((k+1)*cycle s) := Nat.cast_le.mpr (mono _ _ big)
  rw [whole hs] at low hi
  have lb := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small) (frac_nn s n)
  have ub := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr big) (frac_nn s n)
  have spare := mul_le_mul_of_nonneg_left (frac_le hs n) (Nat.cast_nonneg (α:=ℝ) (cycle s))
  push_cast at low hi lb ub
  constructor <;> linarith

end
end ShiftGap.Envelope
