import Rigidity.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The generating function of the number of selected labels in any
deterministic window. At 4 the interval product telescopes exactly. -/
namespace Rigidity
open Finset

theorem atomWeight_filter_pgf (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (z : ℝ) :
    (∑ A ∈ S.powerset, atomWeight S A * z ^ (A.filter P).card) =
      ∏ i ∈ S.filter P, (1 + (z-1)/(i : ℝ)) := by
  rw [prod_filter]
  let f := fun i : ℕ => ((1 : ℝ) / i) * (if P i then z else 1)
  let g := fun i : ℕ => 1 - (1 : ℝ) / i
  calc
    _ = ∏ i ∈ S, (f i + g i) := by
      rw [prod_add f g S]
      apply sum_congr rfl
      intro A _
      unfold atomWeight f g
      rw [prod_mul_distrib, ← prod_filter P (fun _ => z), prod_const]
      ring
    _ = _ := by
      apply prod_congr rfl
      intro i _
      unfold f g
      split <;> ring

/-- A finite identity valid even when the interval starts just after zero. -/
theorem collisionProduct (m N : ℕ) (h : m ≤ N) :
    (∏ j ∈ Ioc m N, (1 + (3 : ℝ) / j)) *
      (((m : ℝ)+1) * (m+2) * (m+3)) = ((N : ℝ)+1) * (N+2) * (N+3) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hn ih =>
    rw [prod_Ioc_succ_top hn, mul_right_comm, ih, Nat.cast_succ]
    have h1 : (0 : ℝ) < N + 1 := by positivity
    field_simp
    ring

/-- Uniform bound on the number of ordered pairs of subsets of active labels.
This is sharper than the coarser constant used in the collision estimate. -/
theorem collisionMoment_sharp (n : ℕ) (hn : 1 ≤ n) :
    (∑ A ∈ (ambient ((n:ℝ)^5)).powerset,
      atomWeight (ambient ((n:ℝ)^5)) A * (4:ℝ) ^ (A.filter fun i => n^4 < i).card) ≤
      (n:ℝ)^3 := by
  have hint : (ambient ((n:ℝ)^5)).filter (fun i => n^4 < i) = Ioc (n^4) (n^5) := by
    unfold ambient
    rw [← Nat.cast_pow, Nat.floor_natCast]
    ext j
    simp only [mem_Ioc, mem_filter, mem_Icc]
    omega
  rw [atomWeight_filter_pgf, hint, show (4 : ℝ) - 1 = 3 by norm_num]
  have h := collisionProduct (n^4) (n^5) (Nat.pow_le_pow_right hn (by decide))
  have hpos : 0 < (((↑(n^4 : ℕ) : ℝ)+1) * (↑(n^4 : ℕ)+2) * (↑(n^4 : ℕ)+3)) :=
    by positivity
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [h]
  push_cast
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb (c : ℝ) (hc : 0 ≤ c) : (n:ℝ)^5 + c ≤ n * ((n:ℝ)^4 + c) := by
    nlinarith
  calc
    _ ≤ ((n:ℝ) * (n^4 + 1)) * (n * ((n:ℝ)^4 + 2)) * (n * ((n:ℝ)^4 + 3)) :=
      mul_le_mul (mul_le_mul (hb 1 (by norm_num)) (hb 2 (by norm_num))
        (by positivity) (by positivity)) (hb 3 (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring

theorem collisionMoment (n : ℕ) (hn : 2 ≤ n) :
    (∑ A ∈ (ambient ((n:ℝ)^5)).powerset,
      atomWeight (ambient ((n:ℝ)^5)) A * (4:ℝ) ^ (A.filter fun i => n^4 < i).card) ≤
      64 * (n:ℝ)^3 := by
  exact (collisionMoment_sharp n (by omega)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end Rigidity
