import Rigidity.LowerQuantReserve

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

section
open LowerPlan

variable (P : LowerPlan k r) (v : Slot k)


variable {N τ : ℝ}

theorem LowerPlan.shortens (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) (u : Slot k)
    (hu : directSplit P.L v u) : 2 * P.time u N τ ≤ P.time v N τ := by
  let U := warp N τ (P.firstChild v)
  have h₀ := P.boundary.trans_le (P.first_bounds v).1
  have h₁ := (P.first_bounds v).1
  have hh : 0 ≤ U :=
    (by norm_num : (0:ℝ) ≤ 1/2).trans
      (warp_bounds (hb.trans (mul_le_mul_of_nonneg_left h₁ hn.le)) ht).1
  have hlast : P.last N τ ≤ N*U*P.b := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (warp_mono hn ht P.boundary h₁) hn.le) P.boundary.le
  have ha (i : Fin (r+1)) :
      P.length v N τ i - 2 * P.length u N τ i ≥
      N*U*(P.duration v i - 2 * P.rem v i) := by
    by_cases hv : v ∈ P.A i
    · by_cases hs : splitBottom P.L v (P.A i)
      · have hwu : u ∉ P.A i := fun h => hs u h hu
        simp [length,duration,rem,hv,hs,hwu]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (warp_mono hn ht h₀ (P.first_le_stage v hs)) hn.le) (P.hw i)
      have he : warp N τ (P.stage i) ≤ U := warp_mono hn ht
        (P.boundary.trans_le (P.stage_bounds i).1) (P.stage_le_first v hs)
      have hll := P.length_nn v hn ht hb i
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hn.le) (P.hw i)
      unfold length duration at hll
      simp only [hv,↓reduceIte] at hll
      by_cases hw : u ∈ P.A i <;> simp [length,duration,rem,hv,hs,hw] <;> nlinarith
    have hwu : u ∉ P.A i := fun h => hv (P.closes i v u hu h)
    simp [length,duration,rem,hv,hwu]
  have hh' := sum_le_sum (s := univ) (fun i _ => ha i)
  rw [sum_sub_distrib,←mul_sum,←mul_sum,sum_sub_distrib,←mul_sum] at hh'
  have hsum : P.b ≤ ∑ i, (P.duration v i - 2*P.rem v i) := by
    rw [sum_sub_distrib,←mul_sum]
    have he := P.shrink v
    unfold firstChild activation at he
    linarith
  rw [sum_sub_distrib,←mul_sum] at hsum
  have hl := hlast.trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hn.le hh))
  unfold time
  linarith

end

/-- The number of rows is of critical order, with no varying loss. -/
theorem lower_plan_at_scale {z : ℝ} (hz : limitingExponent z) {N B : ℝ}
    (hb : 0 < B) (hn : 200*B ≤ N) :
    ∃ (k r : ℕ) (P : LowerPlan k r), 2 ≤ k ∧
      (1/(200*B))^z * N^z ≤ k ∧ B ≤ N*P.b := by
  have hn' : 0 < N := by linarith
  let a := N / (200*B)
  have ha : 1 ≤ a := by unfold a; rw [le_div_iff₀ (by positivity)]; linarith
  have ha' := zero_lt_one.trans_le ha
  let k := ⌊a^z⌋₊ + 1
  have hk : 2 ≤ k := by
    have hle : 1 ≤ ⌊a^z⌋₊ := Nat.le_floor (by simpa using one_le_rpow ha hz.1.le)
    omega
  have he := beta_regular hk
  obtain ⟨r,P,hp⟩ := lowerPlan_exists hk (show 0 < beta k/2 by linarith [he.1])
    (show beta k/2 < beta k by linarith [he.1])
  refine ⟨k,r,P,hk,?_,?_⟩
  · rw [← mul_rpow (by positivity) hn'.le,show 1/(200*B)*N = a by unfold a; ring]
    simpa [k] using (Nat.lt_floor_add_one (a^z)).le
  have hf := (fixed_rate_of_restriction restrict_rule hz k hk).1
  have hl : (k:ℝ)-1 ≤ a^z := by
    simp only [k,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    exact Nat.floor_le (by positivity)
  have hk' : (0:ℝ)<(k:ℝ)-1 := by linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]
  have hr := rpow_le_rpow_of_nonpos hk' hl (show -1/z ≤ 0 from div_nonpos_of_nonpos_of_nonneg
    (by norm_num) hz.1.le)
  rw [← rpow_mul ha'.le,mul_comm z,div_mul_cancel₀ _ hz.1.ne',rpow_neg_one] at hr
  have h₁ : N*a⁻¹ = 200*B := by unfold a; field_simp
  rw [hp]
  nlinarith [mul_le_mul_of_nonneg_left hr hn'.le,mul_le_mul_of_nonneg_left hf hn'.le]

end
end Rigidity
