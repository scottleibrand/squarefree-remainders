import FormMod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Positivity

/-! Dyadic labels of signed (integral) determinants and four ordinary
height bins. The zero determinant gets its own label. -/
namespace Binary
open Finset

lemma division {u v b : ℤ} (bp : 0 < b) (eq : u/b = v/b) : (u-v).natAbs < b.natAbs := by
  have bound (x : ℤ) : x < x/b*b+b := by
    rw [show x/b*b+b = (x/b+1)*b by ring]
    exact (Int.ediv_lt_iff_lt_mul bp).mp (by omega)
  have a := bound u
  have c := Int.ediv_mul_le u bp.ne'
  rw [eq] at a c
  have e := Int.ediv_mul_le v bp.ne'
  have h := bound v
  omega

def height (b x : ℤ) := (4*x-1)/b

lemma in_height {x b : ℤ} (xp : 0 < x) (le : x ≤ b) :
    height b x ∈ Icc (0:ℤ) 3 := by
  have bp := xp.trans_le le
  exact mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) bp.le,by
    have := Int.ediv_lt_of_lt_mul bp (by omega : 4*x-1 < 4*b)
    unfold height;omega⟩

lemma height_diff {x y b : ℤ} (bp : 0 < b) (e : height b x = height b y) :
    4*(x-y).natAbs ≤ b.natAbs := by
  have := division bp e
  omega

def label (J : ℕ) (x : ℤ) : ℕ × ℤ :=
  if x = 0 then (J,0) else (Nat.log 2 x.natAbs,8*x/↑(2^Nat.log 2 x.natAbs:ℕ))

def labels (J : ℕ) := insert (J,(0:ℤ)) (range J ×ˢ Icc (-16:ℤ) 15)

lemma card_labels (J : ℕ) : (labels J).card ≤ 32*J+1 := by
  apply (card_insert_le ..).trans
  rw [card_product,card_range,Int.card_Icc,show ((15:ℤ)+1- -16).toNat = 32 by decide,mul_comm]

variable {J : ℕ} {u v : ℤ} {c : ℕ × ℤ}

lemma in_labels (small : u.natAbs < 2^J) : label J u ∈ labels J := by
  by_cases e : u = 0
  · simp [label,e,labels]
  let k := Nat.log 2 u.natAbs
  have h := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr e) small
  have bound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) u.natAbs
  rw [pow_succ] at bound
  simp only [label,ite_eq_right e]
  apply mem_insert_of_mem
  apply mem_product.mpr
  have p : (0:ℤ) < ↑(2^k:ℕ) := by positivity
  have l : u.natAbs < 2^k*2 := bound
  have a := (Int.le_ediv_iff_mul_le p).mpr (by omega : -16*↑(2^k:ℕ) ≤ 8*u)
  have b := (Int.ediv_lt_iff_lt_mul p).mpr (by omega : 8*u < 16*↑(2^k:ℕ))
  exact ⟨mem_range.mpr h,mem_Icc.mpr ⟨a,Int.le_sub_one_of_lt b⟩⟩

lemma at_zero (small : u.natAbs < 2^J) (e : label J u = c) (l : c.1 = J) :
    u = 0 := by
  by_contra ne
  have h := Nat.log_lt_of_lt_pow (Int.natAbs_ne_zero.mpr ne) small
  rw [← e] at l
  simp only [label,ite_eq_right ne] at l
  exact h.ne l

lemma at_scale (e : label J u = c) (l : c.1 ≠ J) :
    2^c.1 ≤ u.natAbs ∧ 8*u/↑(2^c.1:ℕ) = c.2 := by
  subst c
  have ne : u ≠ 0 := by intro eq; simp [label,eq] at l
  simp only [label,ite_eq_right ne]
  exact ⟨Nat.pow_log_le_self _ (Int.natAbs_ne_zero.mpr ne),trivial⟩

lemma scale_diff (a : label J u = c) (b : label J v = c) (l : c.1 ≠ J) :
    8*(u-v).natAbs ≤ 2^c.1 := by
  have h := division (by positivity : (0:ℤ) < ↑(2^c.1:ℕ))
    ((at_scale a l).2.trans (at_scale b l).2.symm)
  rw [Int.natAbs_natCast] at h
  omega

end Binary
