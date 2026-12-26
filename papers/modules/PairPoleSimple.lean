import PairPoleMatching
import PairPoleShape
import PairSingular

/-! The three reduced forms have no repeated root in characteristic
zero. For a same-side repetition, reinsert the removed square only
after checking that a root cannot be a pole. -/
namespace PairEnergy
open Polynomial PairSingular
variable {K : Type*} [Field K] [CharZero K]

private theorem off_poles (curve : CuspFree) {a b c d : ℕ}
    (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    {z : K} (ha : (a:K)-z ≠ 0) (hb : (b:K)-z ≠ 0)
    (hc : (c:K)-z ≠ 0) (hd : (d:K)-z ≠ 0)
    (root : aeval z (Q4 a b c d) = 0) :
    aeval z (derivative (Q4 a b c d)) ≠ 0 := by
  intro dr
  apply no_root (a := (a:ℚ)) (b := (b:ℚ)) (c := (c:ℚ)) (d := (d:ℚ)) (r := z) curve
  · exact Or.inr (by exact_mod_cast cd)
  · exact_mod_cast ac
  · exact_mod_cast ad
  · exact_mod_cast bc
  · exact_mod_cast bd
  · simpa only [Rat.cast_natCast, neg_sub] using neg_ne_zero.mpr ha
  · simpa only [Rat.cast_natCast, neg_sub] using neg_ne_zero.mpr hb
  · simpa only [Rat.cast_natCast, neg_sub] using neg_ne_zero.mpr hc
  · simpa only [Rat.cast_natCast, neg_sub] using neg_ne_zero.mpr hd
  · simpa only [Rat.cast_natCast] using match_of_double ha hb hc hd root dr

private theorem two_simple {a b : ℕ} (ab : a ≠ b) (z : K) :
    aeval z (derivative (Q2 a b)) ≠ 0 := by
  intro dr
  simp [Q2, pole, derivative_pow, map_ofNat] at dr
  have eq : (a:K) = b := by linear_combination dr/2
  exact ab (by exact_mod_cast eq)

private theorem three_simple (curve : CuspFree) {a b c : ℕ}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {z : K}
    (root : aeval z (Q3 a b c) = 0) :
    aeval z (derivative (Q3 a b c)) ≠ 0 := by
  have ha : (a:K)-z ≠ 0 := by
    intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q3, pole, sub_eq_zero, map_ofNat, ab.symm, ac.symm] at root
  have hb : (b:K)-z ≠ 0 := by
    intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q3, pole, sub_eq_zero, ab, bc.symm] at root
  have hc : (c:K)-z ≠ 0 := by
    intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q3, pole, sub_eq_zero, ac, bc] at root
  have factor : Q4 a a b c = (pole a)^2 * Q3 a b c := by unfold Q4 Q3; ring
  intro dr
  apply off_poles curve bc ab ac ab ac ha ha hb hc
  · simp [factor, root]
  · simp [factor, derivative_mul, root, dr]

private theorem four_simple (curve : CuspFree) {a b c d : ℕ}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {z : K} (root : aeval z (Q4 a b c d) = 0) :
    aeval z (derivative (Q4 a b c d)) ≠ 0 := by
  refine off_poles curve cd ac ad bc bd ?_ ?_ ?_ ?_ root
  · intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q4, pole, sub_eq_zero, ab.symm, ac.symm, ad.symm] at root
  · intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q4, pole, sub_eq_zero, ab, bc.symm, bd.symm] at root
  · intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q4, pole, sub_eq_zero, ac, bc, cd.symm] at root
  · intro eq
    have := sub_eq_zero.mp eq
    subst z
    simp [Q4, pole, sub_eq_zero, ad, bd, cd] at root

theorem simple (curve : CuspFree) {n : Quad} (goodn : good n) (z : K)
    (root : aeval z (P n) = 0) : aeval z (derivative (P n)) ≠ 0 := by
  revert root
  refine by_shape goodn (fun _ => True)
    (fun F => aeval z F = 0 → aeval z (derivative F) ≠ 0)
    (fun _ _ => trivial) ?_ ?_ ?_
  · exact fun _ _ _ _ ab _ => two_simple ab z
  · exact fun _ _ _ _ _ _ ab ac bc => three_simple curve ab ac bc
  · exact fun _ _ _ _ _ _ _ _ ab ac ad bc bd cd => four_simple curve ab ac ad bc bd cd

#print axioms PairEnergy.simple
end PairEnergy
