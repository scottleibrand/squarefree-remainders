import Rigidity.LowerQuantChrono

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

section
open LowerPlan

def LowerPlan.warp (N τ t : ℝ) := 1 - 1 / (2 + τ*log (1+N*t))

def LowerPlan.gap (τ : ℝ) := τ * log (7/6)

def LowerPlan.fraction (τ x : ℝ) := 1/(2 + τ*log (1+x))^2

theorem LowerPlan.fraction_nonneg (τ x : ℝ) : 0 ≤ fraction τ x :=
  div_nonneg zero_le_one (sq_nonneg _)

theorem LowerPlan.gap_pos {τ : ℝ} (ht : 0 < τ) : 0 < gap τ :=
  mul_pos ht (log_pos (by norm_num))

variable {N τ : ℝ}

theorem LowerPlan.warp_bounds {x : ℝ} (hx : 1 ≤ N*x) (ht : 0 < τ) :
    1/2 ≤ warp N τ x ∧ warp N τ x ≤ 1 := by
  have hl := log_nonneg (by linarith : 1 ≤ 1+N*x)
  have hd := show 2 ≤ 2 + τ*log (1+N*x) from le_add_of_nonneg_right (mul_nonneg ht.le hl)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hd
  unfold warp
  exact ⟨by linarith,sub_le_self _ (by positivity)⟩

theorem LowerPlan.warp_mono (hn : 0 < N) (ht : 0 < τ) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    warp N τ x ≤ warp N τ y := by
  have hl := log_nonneg (le_add_of_nonneg_right (mul_pos hn hx).le)
  apply sub_le_sub_left
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left h hn.le) _)) ht.le) _

theorem LowerPlan.warp_gap (hn : 0 < N) (ht : 0 < τ) {x y T : ℝ} (hx : 0 < x)
    (hl : x ≤ T/2) (hu : 3/4*T ≤ y) (hb : 1 ≤ N*T) :
    gap τ * fraction τ (N*T) ≤ warp N τ y - warp N τ x := by
  have hp : 0 < T := by linarith
  refine le_trans ?_ (sub_le_sub (warp_mono hn ht (by positivity : 0 < 3/4*T) hu)
    (warp_mono hn ht hx hl))
  let A := 2 + τ*log (1+N*(T/2))
  let B := 2 + τ*log (1+N*(3/4*T))
  let C := 2 + τ*log (1+N*T)
  have ha : 0 < A := by
    have : 0 ≤ log (1+N*(T/2)) := log_nonneg (le_add_of_nonneg_right (by positivity))
    unfold A; positivity
  have hg : gap τ ≤ B - A := by
    unfold A B gap
    rw [add_sub_add_left_eq_sub,←mul_sub,←log_div (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left (log_le_log (by norm_num) ?_) ht.le
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hab : A ≤ B := by linarith [gap_pos ht]
  have hbc : B ≤ C := add_le_add_right (mul_le_mul_of_nonneg_left (log_le_log
    (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left (by linarith : 3/4*T ≤ T) hn.le) _))
      ht.le) _
  have hb' := ha.trans_le hab
  change _ * (1 / C^2) ≤ (1-1/B)-(1-1/A)
  rw [sub_sub_sub_cancel_left,show 1/A-1/B=(B-A)/(A*B) by field_simp,←mul_div_assoc,mul_one]
  exact div_le_div₀ (sub_nonneg.mpr hab) hg (by positivity) (by
    rw [sq]
    exact mul_le_mul (hab.trans hbc) hbc hb'.le (ha.le.trans (hab.trans hbc)))

variable (P : LowerPlan k r) (v : Slot k)

theorem LowerPlan.warp_step (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) (i : Fin (r+1)) :
    (if 3/4 * P.activation v ≤ P.stage i then P.duration v i else 0) *
        (gap τ * fraction τ (N*P.activation v)) / 32 ≤
      (warp N τ (P.stage i) - warp N τ (P.firstChild v)) *
        P.duration v i * (P.g i v - 1) := by
  by_cases hv : v ∈ P.A i
  · have he := P.localBound i v hv
    have hp := P.duration_nonneg v i
    have h₀ := P.boundary.trans_le (P.first_bounds v).1
    have h₁ := (P.first_bounds v).2
    by_cases h : 3/4 * P.activation v ≤ P.stage i
    · have hbot : splitBottom P.L v (P.A i) := by
        by_contra hb
        linarith [P.stage_le_first v hb]
      simp only [h,↓reduceIte]
      rw [div_eq_mul_inv, mul_comm (P.duration v i) (gap _ * _)]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (warp_gap hn ht h₀ h₁ h
        (hb.trans (mul_le_mul_of_nonneg_left (P.activation_bounds v).1 hn.le))) hp)
        (by linarith [(he.1 hbot).1]) (by norm_num) ?_
      exact mul_nonneg (sub_nonneg.mpr (warp_mono hn ht h₀ (P.first_le_stage v hbot))) hp
    simp only [h,↓reduceIte,zero_mul,zero_div]
    by_cases hb : splitBottom P.L v (P.A i)
    · exact mul_nonneg (mul_nonneg
        (sub_nonneg.mpr (warp_mono hn ht h₀ (P.first_le_stage v hb))) hp) (by linarith [(he.1 hb).1])
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (warp_mono hn ht (P.boundary.trans_le (P.stage_bounds i).1)
        (P.stage_le_first v hb))) hp) (by linarith [he.2.1 hb])
  simp [duration,hv]

end

end
end Rigidity
