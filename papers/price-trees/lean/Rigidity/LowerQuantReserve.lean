import Rigidity.LowerQuantWarp

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

section
open LowerPlan

variable (P : LowerPlan k r) (v : Slot k)


def LowerPlan.length (N τ : ℝ) (i : Fin (r+1)) := N * warp N τ (P.stage i) * P.duration v i

def LowerPlan.last (N τ : ℝ) := N * warp N τ P.b * P.b

def LowerPlan.time (N τ : ℝ) := P.last N τ + ∑ i, P.length v N τ i

variable {N τ : ℝ}

theorem LowerPlan.warped_total (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) :
    gap τ * fraction τ (N*P.activation v) * (N*P.activation v) / 128 + P.last N τ ≤
        ∑ i, P.length v N τ i * (P.g i v - 1) := by
  let U := warp N τ (P.firstChild v)
  let V := P.activation v
  have hp : 0 < V := P.boundary.trans_le (P.activation_bounds v).1
  have hb' := (P.first_bounds v).1
  have hu : 0 ≤ U := by
    have he := hb.trans (mul_le_mul_of_nonneg_left hb' hn.le)
    exact (by norm_num : (0:ℝ) ≤ 1/2).trans (warp_bounds he ht).1
  have hlast : P.last N τ ≤ N * U * P.b :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (warp_mono hn ht P.boundary hb') hn.le)
      P.boundary.le
  have hpay : P.last N τ ≤ ∑ i, N*U * (P.duration v i * (P.g i v - 1)) := by
    rw [← mul_sum]
    exact hlast.trans (mul_le_mul_of_nonneg_left (P.credit v).le (mul_nonneg hn.le hu))
  have h₁ := sum_le_sum (s := univ) fun i _ => P.warp_step v hn ht hb i
  simp only [div_eq_mul_inv,←sum_mul] at h₁
  have h₂ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (P.top_width v) (show 0 ≤ gap τ * fraction τ (N*P.activation v) from
      mul_nonneg (gap_pos ht).le (fraction_nonneg _ _))) (by norm_num : 0 ≤ (32:ℝ)⁻¹)).trans h₁
  have he := add_le_add (mul_le_mul_of_nonneg_left h₂ hn.le) hpay
  rw [mul_sum,sum_add_distrib.symm] at he
  refine le_trans ?_ (he.trans ?_)
  · exact le_of_eq (by ring)
  apply sum_le_sum
  intro i _
  unfold length
  unfold U
  exact le_of_eq (by ring)

theorem LowerPlan.length_bounds (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) (i : Fin (r+1)) :
    N / 2 * P.duration v i ≤ P.length v N τ i ∧ P.length v N τ i ≤ N * P.duration v i := by
  have h := warp_bounds (hb.trans (mul_le_mul_of_nonneg_left (P.stage_bounds i).1 hn.le)) ht
  exact ⟨mul_le_mul_of_nonneg_right (by nlinarith [h.1]) (P.duration_nonneg v i),
    mul_le_mul_of_nonneg_right (by nlinarith [h.2]) (P.duration_nonneg v i)⟩

theorem LowerPlan.time_bounds (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) :
    N / 2 * P.activation v ≤ P.time v N τ ∧ P.time v N τ ≤ N * P.activation v := by
  have h := warp_bounds hb ht
  unfold time activation last
  simp only [mul_add,mul_sum]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_right (by nlinarith [h.1]) P.boundary.le)
      (sum_le_sum fun i _ => (P.length_bounds v hn ht hb i).1),
    add_le_add (mul_le_mul_of_nonneg_right (by nlinarith [h.2]) P.boundary.le)
      (sum_le_sum fun i _ => (P.length_bounds v hn ht hb i).2)⟩

theorem LowerPlan.length_nn (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) (i : Fin (r+1)) :
    0 ≤ P.length v N τ i :=
  (mul_nonneg (by positivity) (P.duration_nonneg v i)).trans (P.length_bounds v hn ht hb i).1

theorem LowerPlan.warped_prefix (hn : 0 < N) (ht : 0 < τ) (hb : 1 ≤ N*P.b) (I : Finset (Fin (r+1)))
    (hI : ∀ i j, i ≤ j → j ∈ I → i ∈ I) :
    min ((∑ i ∈ I, P.length v N τ i)/32)
      (gap τ * fraction τ (N*P.activation v) * (N*P.activation v) / 128 + P.last N τ) ≤
      ∑ i ∈ I, P.length v N τ i * (P.g i v - 1) := by
  by_cases hs : ∀ i ∈ I, splitBottom P.L v (P.A i)
  · apply le_trans (min_le_left ..)
    rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro i hi
    by_cases hv : v ∈ P.A i
    · have he := ((P.localBound i v hv).1 (hs i hi)).1
      exact mul_le_mul_of_nonneg_left (by linarith) (P.length_nn v hn ht hb i)
    simp [length,duration,hv]
  push Not at hs
  obtain ⟨i,hi,hneg⟩ := hs
  unfold splitBottom at hneg
  push Not at hneg
  obtain ⟨w,hw,hd⟩ := hneg
  refine le_trans (min_le_right ..) ((P.warped_total v hn ht hb).trans ?_)
  rw [← sum_add_sum_compl I]
  apply add_le_of_nonpos_right
  refine sum_nonpos fun j hj => ?_
  have hh : i ≤ j := le_of_not_gt fun h => (mem_compl.mp hj) (hI j i h.le hi)
  have hw' := P.grows hh hw
  have hn' : ¬ splitBottom P.L v (P.A j) := fun hh => hh w hw' hd
  have hu := (P.localBound j v (P.closes j v w hd hw')).2.1 hn'
  exact mul_nonpos_of_nonneg_of_nonpos (P.length_nn v hn ht hb j) (by linarith)

end

end
end Rigidity
