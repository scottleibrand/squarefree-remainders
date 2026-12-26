import Geometry
open Finset
namespace Radar
def bits (R : Sites) := R.fold (fun a b : ℕ => a ||| b) (0 : ℕ) (fun i => (2:ℕ)^i)
def unionMask (b L : ℕ) (A : Sites) :=
  A.fold (· ||| ·) (b ||| (b <<< L)) (fun x => b <<< x)
def words (R T : Sites) (L M q : ℕ) :=
  let b := bits R
  let target := (2:ℕ)^M-1
  (T.powersetCard q).filter (fun A => unionMask b L A = target)
def hit (R A : Sites) (L z : ℕ) :=
  z ∈ base R L ∨ ∃ x ∈ A, z ∈ move R x
def valid (R A : Sites) (L M : ℕ) := ∀ z, hit R A L z ↔ z < M
theorem bitsAt (R : Sites) (z : ℕ) : (bits R).testBit z = true ↔ z ∈ R := by
  induction R using Finset.induction_on with
  | empty => simp [bits]
  | @insert x S hx ih =>
    unfold bits at *
    simp only [fold_insert hx,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,mem_insert]
    rw [eq_comm]
theorem shiftAt (R : Sites) (x z : ℕ) : (bits R <<< x).testBit z = true ↔ z ∈ move R x := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,bitsAt,move,mem_image]
  constructor
  · rintro ⟨h,r⟩;exact ⟨_,r,by omega⟩
  · rintro ⟨r,hr,rfl⟩;simp [hr]
theorem unionAt (R A : Sites) (L z : ℕ) :
    (unionMask (bits R) L A).testBit z = true ↔ hit R A L z := by
  induction A using Finset.induction_on with
  | empty => simp only [unionMask,fold_empty,Nat.testBit_or,Bool.or_eq_true,bitsAt,shiftAt,hit,base,mem_union];simp
  | @insert x S hx ih =>
    unfold unionMask at *
    simp only [fold_insert hx,Nat.testBit_or,Bool.or_eq_true,shiftAt,ih]
    simp [hit,or_left_comm]
theorem maskEq (R A : Sites) (L M : ℕ) :
    unionMask (bits R) L A = 2^M-1 ↔ valid R A L M := by
  constructor
  · intro e z;rw [← unionAt,e,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  · intro v
    apply Nat.eq_of_testBit_eq
    intro z
    apply Bool.eq_iff_iff.mpr
    rw [unionAt,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,v z]
theorem word {R T A : Sites} {L M q : ℕ} : A ∈ words R T L M q ↔
    (A ⊆ T ∧ A.card = q) ∧ valid R A L M := by
  simp only [words,mem_filter,mem_powersetCard,maskEq]

def dense : Sites := Icc 521 531 ∪ Icc 532 543
def oddTx : Sites := (range 23).image fun i => 2*i+1
def gaps : Sites := (range 1546).filter fun i =>
    i < 48 ∨ i ≥ 1498 ∨ i%10 = 2 ∨ i%10 = 6 ∨ i%10 = 8
theorem witnesses :
    dense.card = 23 ∧ dense ⊆ Ioo 0 1063 ∧ oddTx.card = 23 ∧ oddTx ⊆ Ioo 0 48 ∧
    gaps.card = 531 ∧ valid gaps oddTx 48 1594 ∧ valid (range 531) dense 1063 1594 ∧
    (words gaps oddTx 48 1594 5).card = 32896 ∧
    (words (range 531) dense 1063 1594 5).card = 32395 ∧
    (words (range 531) dense 1063 1594 6).card = 99561 := by
  rw [← maskEq,← maskEq]
  native_decide
end Radar
