import EnvelopeRate
import Mathlib.Analysis.Real.Pi.Bounds

/-! For residue 127, divisibility by 9 blocks the exponents divisible by 6.
Divisibility by 25 blocks exponents congruent to 1 modulo 20. Checking a
common period suffices without proving that either period is minimal. -/
namespace Slope
open ShiftGap ShiftGap.Envelope Finset Real

private def survivors :=
  (range 120).filter fun i => (2:ℕ)^(1+i)%9 ≠ 1 ∧ (2:ℕ)^(1+i)%25 ≠ 2

set_option maxRecDepth 4096 in
private theorem survivor_count : count ({3,5}:Finset ℕ) 127 120 = 94 := by
  have e : left {3,5} 127 120 = survivors := by
    ext i
    rw [left_mem,survivors,mem_filter,mem_range]
    simp only [forall_mem_insert,mem_singleton,forall_eq,Hit,Nat.ModEq]
    rfl
  rw [count,e]
  decide +kernel

theorem small_cover : θ ≤ 47/60 := by
  have hs : Good {3,5} := by
    simp only [Good,forall_mem_insert,mem_singleton,forall_eq,Allowed]
    decide
  have p3 : period 3 ∣ 6 := orderOf_dvd_of_pow_eq_one (by decide +kernel)
  have p5 : period 5 ∣ 20 := orderOf_dvd_of_pow_eq_one (by decide +kernel)
  have dvd : cycle {3,5} ∣ 120 := by
    rw [cycle,prod_insert (by decide),prod_singleton]
    exact Nat.mul_dvd_mul p3 p5
  obtain ⟨k,hk⟩ := dvd
  rw [Nat.mul_comm] at hk
  have h := whole hs 127 k
  rw [← hk,survivor_count] at h
  norm_num at h
  linarith only [lower hs 127,h]

theorem upper : θ ≤ 8 / Real.pi^2 := by
  apply small_cover.trans
  have p : Real.pi^2 ≤ 10 :=
    (pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le _).trans (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  linarith

#print axioms upper

end Slope
