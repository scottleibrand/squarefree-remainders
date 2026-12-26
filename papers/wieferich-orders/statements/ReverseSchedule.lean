import CooperationTree
import CyclePrimitive

/-! Necessary conditions for realizing one arithmetic progression per leaf. -/
namespace FuturePair.Reverse
open Finset ShiftGap
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem square {p d : ℕ} (hp : Allowed p) (h : period p ∣ d) :
    p^2 ∣ 2^d - 1 := by
  have a := (periodic hp).mpr (Nat.modEq_zero_iff_dvd.mpr h)
  rw [pow_zero] at a
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp a.symm

/-- Distinct addresses at full period force distinct primes even when reuse
    was allowed initially. -/
theorem distinct {d n : ℕ} (s : Finset ℕ) (p : ℕ → ℕ)
    (addr : ∀ x ∈ s, x < d)
    (full : ∀ x ∈ s, Allowed (p x) ∧ period (p x) = d ∧ Hit (p x) n x) :
    (s.image p).card = s.card := by
  apply card_image_of_injOn
  intro x hx y hy e
  obtain ⟨a,b,c⟩ := full x hx
  have h := (full y hy).2.2
  rw [← e] at h
  have l := (periodic a).mp (Nat.ModEq.trans c (Nat.ModEq.symm h))
  rw [b] at l
  unfold Nat.ModEq at l
  rwa [Nat.mod_eq_of_lt (addr x hx),Nat.mod_eq_of_lt (addr y hy)] at l

theorem prodOne {m : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, p ≡ 1 [MOD m]) :
    modulus s ≡ 1 [MOD m] := by
  unfold modulus
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a u ha ih =>
    rw [prod_insert ha]
    simpa using ((h a (mem_insert_self ..)).pow 2).mul
      (ih (fun p hp => h p (mem_insert_of_mem hp)))

/-- A short quotient obstruction, with the external bound B explicit.
The finite test only has to refute squares of the form N*h. -/
theorem obstruction {B N m k : ℕ} (s : Finset ℕ)
    (pos : 0 < N) (bp : 0 < B) (res : N ≡ 1 [MOD m])
    (rows : ∀ p ∈ s, Allowed p ∧ B ≤ p ∧ p ≡ 1 [MOD m] ∧ p^2 ∣ N)
    (screen : ∀ h : ℕ, 0 < h → h ≤ N / ((B^2)^k) → h ≡ 1 [MOD m] →
      ∀ y : ℕ, N*h ≠ y^2) : s.card < k := by
  by_contra! le
  have mul : modulus s ∣ N :=
    Nat.modEq_zero_iff_dvd.mp (sameClass (fun p hp => (rows p hp).1)
      (fun p hp => Nat.modEq_zero_iff_dvd.mpr (rows p hp).2.2.2))
  obtain ⟨h,he⟩ := mul
  have hp : 0 < h := Nat.pos_of_ne_zero (by
    intro z
    rw [z,mul_zero] at he
    omega)
  have small : h ≤ N / ((B^2)^k) := by
    rw [Nat.le_div_iff_mul_le (by positivity),he,mul_comm h]
    apply Nat.mul_le_mul_right
    apply (Nat.pow_le_pow_right (by positivity : 0 < B^2) le).trans
    rw [← prod_const]
    exact prod_le_prod fun p h => Nat.pow_le_pow_left (rows p h).2.1 _
  have hh : h ≡ 1 [MOD m] := by
    have v := (prodOne s (fun p hp => (rows p hp).2.2.1)).mul_right h
    rw [← he,one_mul] at v
    exact v.symm.trans res
  apply screen h hp small hh ((∏ p ∈ s, p)*h)
  rw [he]
  unfold modulus
  rw [prod_pow]
  ring

/-- If each order is granted k rows first, the excess at the orders
with more than k entries must pay the entire residual demand. -/
theorem crowded (D : Finset ℕ) (n cap w : ℕ → ℝ) (k G : ℝ)
    (count : ∀ d ∈ D, n d ≤ cap d)
    (weight : ∀ d ∈ D, 0 ≤ w d)
    (needed : G ≤ ∑ d ∈ D, n d * w d) :
    G - ∑ d ∈ D, min k (cap d) * w d ≤
      ∑ d ∈ D with k < n d, (cap d - k) * w d := by
  rw [sub_le_iff_le_add',sum_filter,← sum_add_distrib]
  apply needed.trans
  apply sum_le_sum
  intro d hd
  by_cases h : k < n d
  · rw [ite_eq_left h,min_eq_left (h.le.trans (count d hd)),← add_mul,add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (count d hd) (weight d hd)
  rw [ite_eq_right h,add_zero]
  exact mul_le_mul_of_nonneg_right (le_min (not_lt.mp h) (count d hd)) (weight d hd)

/-- Greedy upper certificate at any chosen price z per used order. -/
theorem budget {D U : Finset ℕ} (sub : U ⊆ D) (value : ℕ → ℝ) (z : ℝ) :
    ∑ i ∈ U, value i ≤ U.card*z + ∑ i ∈ D, max 0 (value i-z) := by
  have h : (∑ i ∈ U, (value i-z)) ≤ ∑ i ∈ D, max 0 (value i-z) :=
    (sum_le_sum (fun i _ => le_max_right 0 (value i-z))).trans
      (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => le_max_left ..)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
  linarith

#print axioms crowded
#print axioms budget
#print axioms square
#print axioms distinct
#print axioms obstruction
end
end FuturePair.Reverse
