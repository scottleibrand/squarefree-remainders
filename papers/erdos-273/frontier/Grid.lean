import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Conditional rules used by the period-55440 branch calculation.
    The search and the six-phase CRT orbit enumeration are external. -/
namespace Grid273
open Finset

/-- A row may remove one surviving address. Count columns only on the
    remaining width. Overlapping points may be charged in full. -/
theorem projection {r c rows cols dots x y holes : ℤ}
    (xr : max 0 (r - rows) ≤ x) (yc : max 0 (c - cols) ≤ y)
    (rem : x*y ≤ holes + dots) :
    c * max 0 (r-rows) - cols * max 0 (r-rows) - dots ≤ holes := by
  have ha := mul_le_mul xr yc (le_max_left ..) ((le_max_left ..).trans xr)
  have hb := mul_le_mul_of_nonneg_left (le_max_right 0 (c-cols)) (le_max_left 0 (r-rows))
  linarith

/-- If the best possible charges are exhausted then a strict improvement
    at even one position is impossible. -/
theorem exactAtMinimum {s : Finset ℕ} {lo actual : ℕ → ℤ}
    (valid : ∀ i ∈ s, lo i ≤ actual i)
    (equal : ∑ i ∈ s, actual i = ∑ i ∈ s, lo i) :
    ∀ i ∈ s, lo i = actual i := by
  intro i hi
  by_contra h
  have bad := sum_lt_sum valid ⟨i,hi,lt_of_le_of_ne (valid i hi) h⟩
  exact (ne_of_lt bad) equal.symm

theorem tradeoff {G H : ℤ} (bound : 127415 ≤ 16*G+H) :
    2551 - 16*(G-7804) ≤ H := by omega

#print axioms projection
#print axioms exactAtMinimum
#print axioms tradeoff

variable {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
/-- Interpolation and extension of the certified segment. -/
theorem segment {G H t : R} (a : 64981 ≤ 8*G+H) (b : 72787 ≤ 9*G+H)
    (lo : 8 ≤ t) (hi : t ≤ 9) : 7806*t+2533 ≤ t*G+H := by
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),
            mul_le_mul_of_nonneg_left b (sub_nonneg.mpr lo)]

theorem ray {G H t : R} (a : 7804 ≤ G) (b : 72787 ≤ 9*G+H)
    (lo : 9 ≤ t) : 7804*t+2551 ≤ t*G+H := by
  linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr lo)]

theorem sharp {t : R} (witness : 7804*t+2551 ≤ 7806*t+2533) : 9 ≤ t := by
  linarith
#print axioms segment
#print axioms ray
#print axioms sharp

/-- The same placement controls both the local floor and the upper
    bound on what the other smooth classes can remove. -/
theorem escape {f start hits gaps outside price rest : R}
    (localFloor : f ≤ gaps) (outsideCeiling : outside ≤ price)
    (grid : start - hits ≤ gaps) (left : gaps - outside ≤ rest) :
    max f (start - hits) - price ≤ rest :=
  (sub_le_sub (max_le localFloor grid) outsideCeiling).trans left

/-- Replacing the current prefix by a longer one cannot increase the
    largest number of survivors in a class of fixed modulus. -/
theorem price {s t : Finset ℕ} (h : t ⊆ s) (d a : ℕ) :
    (t.filter fun x => x%d=a).card ≤ (s.filter fun x => x%d=a).card := by
  exact card_le_card (filter_subset_filter _ h)
#print axioms escape
#print axioms price
end Grid273
