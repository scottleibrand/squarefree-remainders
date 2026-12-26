import Charges
import Mathlib.Data.Fin.VecNotation
open Finset
namespace Radar
abbrev I := Fin 5
def pack (f : I → Bool) : Row := Fin.ofNat 32
  ((f 0).toNat + 2*(f 1).toNat + 4*(f 2).toNat + 8*(f 3).toNat + 16*(f 4).toNat)
theorem unpack (f : I → Bool) (i : I) : digit (pack f) i = f i := by
  have aux : ∀ a b c d e : Bool, ∀ k : I,
      digit (pack ![a,b,c,d,e]) k = (![a,b,c,d,e] : I → Bool) k := by decide
  have hf : f = ![f 0, f 1, f 2, f 3, f 4] := by funext k; fin_cases k <;> rfl
  rw [hf]; exact aux _ _ _ _ _ _
variable {M : ℕ}
def W (R : Finset (ZMod M)) (t : I → ZMod M) (g : ZMod M) := pack fun i => decide (g - t i ∈ R)
@[simp] theorem bitW (R : Finset (ZMod M)) (t : I → ZMod M) (g : ZMod M) (i : I) :
    digit (W R t g) i = decide (g - t i ∈ R) := unpack _ _
def front (f : I → Row) : ℤ := c01 (f 0) (f 1) + c02 (f 0) (f 2) + c03 (f 0) (f 3) + c04 (f 0) (f 4) + c12 (f 1) (f 2) + c13 (f 1) (f 3) + c14 (f 1) (f 4) + c23 (f 2) (f 3) + c24 (f 2) (f 4) + c34 (f 3) (f 4)
theorem frontBound (f : I → Row) (h : ∀ i, ok (f i) = true)
    (e : ∀ i j, digit (f i) j = digit (f j) i) :
    front f ≤ 384 * (3 * (wt (f 0) + wt (f 1) + wt (f 2) + wt (f 3) + wt (f 4)) - 25) := by
  have t := forwardChecked
  unfold forwardTest at t
  have t := useRow t (f 0)
  simp only [h, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 1)
  simp only [h, e 1 0, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 2)
  simp only [h, e 2 0, e 2 1, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 3)
  simp only [h, e 3 0, e 3 1, e 3 2, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 4)
  simp only [h, e 4 0, e 4 1, e 4 2, e 4 3, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or, decide_eq_true_eq] at t
  exact t
def back (f : I → Row) : ℤ := c01 (f 1) (f 0) + c02 (f 2) (f 0) + c03 (f 3) (f 0) + c04 (f 4) (f 0) + c12 (f 2) (f 1) + c13 (f 3) (f 1) + c14 (f 4) (f 1) + c23 (f 3) (f 2) + c24 (f 4) (f 2) + c34 (f 4) (f 3)
theorem backBound (f : I → Row) (h : ∀ i, ok (f i) = true)
    (b : Bool) (e : ∀ i, digit (f i) i = b) : back f ≥ 0 := by
  have t := reverseChecked b
  unfold reverseTest at t
  have t := useRow t (f 0)
  simp only [h, e 0, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 1)
  simp only [h, e 1, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 2)
  simp only [h, e 2, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 3)
  simp only [h, e 3, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or] at t
  have t := useRow t (f 4)
  simp only [h, e 4, beq_self_eq_true, Bool.true_and, Bool.not_true, Bool.false_or, decide_eq_true_eq] at t
  exact t
def Covered (R : Finset (ZMod M)) (t : I → ZMod M) (i j : I) :=
  ∀ g, g - t 0 ∈ R ∨ g - t 1 ∈ R ∨ g - t i ∈ R ∨ g - t j ∈ R
theorem triangle [NeZero M] (R : Finset (ZMod M)) (t : I → ZMod M)
    (h23 : Covered R t 2 3) (h24 : Covered R t 2 4) (h34 : Covered R t 3 4) :
    M ≤ 3 * R.card := by
  have okW (g : ZMod M) : ok (W R t g) = true := by
    simp only [ok, bitW, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    specialize h23 g; specialize h24 g; specialize h34 g
    tauto
  let F (g : ZMod M) (i : I) := W R t (g - t i)
  let V (g : ZMod M) (i : I) := W R t (g + t i)
  have fw (g : ZMod M) := frontBound (F g) (fun _ => okW _) (by
    intro i j; simp only [F, bitW, sub_right_comm g (t i) (t j)])
  have rv (g : ZMod M) := backBound (V g) (fun _ => okW _) (decide (g ∈ R)) (by
    intro i; simp [V])
  have shift (a : ZMod M) (f : ZMod M → ℤ) : (∑ g, f (g - a)) = ∑ g, f g :=
    (Equiv.subRight a).sum_comp f
  have pair (c : Row → Row → ℤ) (i j : I) :
      (∑ g, c (V g j) (V g i)) = ∑ g, c (F g i) (F g j) := by
    rw [← shift (t i + t j) (fun g => c (V g j) (V g i))]
    apply sum_congr rfl
    intro g _
    simp only [F, V, ← sub_sub, sub_add_cancel, show g - t i - t j + t i = g - t j by rw [sub_right_comm, sub_add_cancel]]
  have both : (∑ g, back (V g)) = ∑ g, front (F g) := by
    simp only [back, front, sum_add_distrib, pair]
  have mass (i : I) : (∑ g, wt (F g i)) = 5 * (R.card : ℤ) := by
    rw [show (∑ g, wt (F g i)) = ∑ g, wt (W R t g) from shift (t i) (fun g => wt (W R t g))]
    have one (j : I) : (∑ g, (if digit (W R t g) j then (1 : ℤ) else 0)) = R.card := by
      simp only [bitW, decide_eq_true_eq]
      rw [shift (t j) (fun g => if g ∈ R then (1 : ℤ) else 0)]
      simp
    simp only [wt, sum_add_distrib, one]; ring
  have u := sum_le_sum (s := (univ : Finset (ZMod M))) (fun g _ => fw g)
  have l := sum_nonneg (s := (univ : Finset (ZMod M))) (fun g _ => rv g)
  rw [both] at l
  simp only [← mul_sum, sum_sub_distrib, sum_add_distrib, mass, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at u
  omega
end Radar
