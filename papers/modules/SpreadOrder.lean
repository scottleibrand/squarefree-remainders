import SpreadMixing
import ShiftErdos
import Mathlib.Analysis.PSeries

/-! Apply the prime-square estimate to the cyclic subgroup of powers of two. -/
namespace Spread.Binary
open Finset Real ShiftGap ShiftGap.Orders
open scoped Classical Pointwise
noncomputable section

def exceptional (q : ℕ) := Allowed q ∧ W q

variable {q : ℕ}

lemma large (h : exceptional q) : 8 < q := by
  by_contra! le
  have eq : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by
    have := h.1.2; omega
  have w : 2^(q-1) % (q^2) = 1 % (q^2) := h.2
  rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> revert w <;> decide

lemma pos (h : exceptional q) : 0 < ord q := ord_pos h.1
lemma short (h : exceptional q) : ord q < q := by
  have hi := h.1.2
  have le := Nat.le_of_dvd (by omega : 0 < q-1) (ord_dvd h.1)
  omega

lemma powers_one (h : exceptional q) : (2:Sq q)^(ord q) = 1 := by
  let _ : Fact q.Prime := ⟨h.1.1⟩
  let x := (2:Sq q)^(ord q)-1
  have zero : red q x = 0 := by
    unfold x
    rw [map_sub,map_pow,map_ofNat,map_one,sub_eq_zero]
    exact orderOf_dvd_iff_pow_eq_one.mp (dvd_refl _)
  have square := kill_red zero zero
  have mul : (q:Sq q)*x = 0 := kill_red (by rw [map_natCast];simp) zero
  have eq (k : ℕ) : (x+1)^k = k*x + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,ih,Nat.cast_succ]
      calc
        _ = k*(x*x) + (k+1)*x + 1 := by ring
        _ = _ := by rw [square,mul_zero,zero_add]
  have dvd : period q ∣ ord q*q := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    have e := eq q
    rw [show x+1 = (2:Sq q)^(ord q) from sub_add_cancel ..,mul,zero_add] at e
    rwa [pow_mul]
  have per : period q ∣ q-1 := (ord_iff (q:=q^2)).mpr h.2
  have co : q.Coprime (period q) :=
    Nat.Coprime.of_dvd_right per (h.1.1.coprime_iff_not_dvd.mpr (fun d =>
      have hi := h.1.2
      have := Nat.le_of_dvd (by omega : 0 < q-1) d
      by omega))
  exact orderOf_dvd_iff_pow_eq_one.mp (co.symm.dvd_of_dvd_mul_right dvd)

lemma period_eq (h : exceptional q) : period q = ord q :=
  Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (powers_one h)) divides

lemma eq_pow (h : exceptional q) (i j : ℕ) :
    (2:Sq q)^i = 2^j ↔ i ≡ j [MOD ord q] := by
  rw [(finOrder h.1).pow_eq_pow_iff_modEq]
  change i ≡ j [MOD period q] ↔ _
  rw [period_eq h]

lemma base_order (h : exceptional q) : IsOfFinOrder (2 : ZMod q) :=
  orderOf_pos_iff.mp (pos h)

lemma q_bound (h : exceptional q) : q < 2^(ord q) := by
  have lo := pos h
  have one := one_lt_pow₀ (by decide : 1 < (2:ℕ)) lo.ne'
  have d := (Nat.modEq_iff_dvd' one.le).mp (ord_iff.mp (dvd_refl (ord q))).symm
  have := Nat.le_of_dvd (by omega : 0 < 2^ord q - 1) d
  omega

end
end Spread.Binary
