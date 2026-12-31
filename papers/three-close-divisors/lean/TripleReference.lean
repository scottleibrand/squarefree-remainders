import TripleRefund
namespace TripleCount
open Real Finset MeasureTheory TripleEntropy
noncomputable section

def flatBend (s : ℝ) := bend (max (3/2) s)
def energy (v s : ℝ) := loss v (flatBend s)
def node (K i : ℕ) := (i:ℝ)/K
def reference (K i : ℕ) :=
  (K:ℝ) * ∫ s in node K i..node K (i+1), flatBend s

lemma bendPos (s : ℝ) : 0 < flatBend s := by
  have z : 1 < max ((3:ℝ)/2) s := lt_max_of_lt_left (by norm_num)
  exact log_pos ((one_lt_div (by linarith : 0 < max (3/2) s - 1)).mpr (by linarith))

lemma bendCont : Continuous flatBend := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  exact (bend_deriv (show 1 < max ((3:ℝ)/2) s from
    lt_max_of_lt_left (by norm_num))).continuousAt.comp
      (show ContinuousAt (fun x => max ((3:ℝ)/2) x) s by fun_prop)

lemma energyCont {v : ℝ} (hv : 0 < v) : Continuous (energy v) := by
  have c := continuous_const (y:=v) |>.mul bendCont
  exact (c.sub continuous_const).sub (c.log fun x => (mul_pos hv (bendPos x)).ne')

lemma energyProfile {v : ℝ} (hv : 0 < v) (eq : equation v = 0) :
    (∫ s in (0:ℝ)..TripleEntropy.join v, energy v s) = profile v := by
  have j : 3/2 < TripleEntropy.join v := (join_range hv eq).1
  have c := energyCont hv
  have l : (∫ s in (0:ℝ)..(3:ℝ)/2, energy v s) =
      ∫ _ in (0:ℝ)..(3:ℝ)/2, loss v (log 3) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 3/2)] at hx
    rw [energy,flatBend,max_eq_left hx.2,bot]
  have r : (∫ s in (3:ℝ)/2..TripleEntropy.join v, energy v s) =
      ∫ s in (3:ℝ)/2..TripleEntropy.join v, loss v (bend s) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le j.le] at hx
    rw [energy,flatBend,max_eq_right hx.1]
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(3:ℝ)/2)
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),l,r,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  rfl

lemma cellEnergy {v : ℝ} (hv : 0 < v) {K : ℕ} (hk : 0 < K) (i : ℕ) :
    0 < reference K i ∧ loss v (reference K i) ≤
      (K:ℝ) * ∫ s in node K i..node K (i+1), energy v s := by
  have p : (0:ℝ) < K := by positivity
  have a : node K i < node K (i+1) := by unfold node;gcongr;omega
  have width : (K:ℝ)*(node K (i+1)-node K i) = 1 := by
    unfold node;push_cast;field_simp;ring
  have pos : 0 < reference K i := by
    apply mul_pos p
    exact intervalIntegral.integral_pos a bendCont.continuousOn (fun x _ => (bendPos x).le) ⟨_,Set.left_mem_Icc.mpr a.le,bendPos _⟩
  let u := reference K i
  let F := fun s => loss v u + (v-u⁻¹)*(flatBend s-u)
  have cf : Continuous F := continuous_const.add (continuous_const.mul
    (bendCont.sub continuous_const))
  have ub : (∫ s in node K i..node K (i+1), F s) ≤
      ∫ s in node K i..node K (i+1), energy v s := by
    refine intervalIntegral.integral_mono_on a.le (cf.intervalIntegrable _ _)
      ((energyCont hv).intervalIntegrable _ _) ?_
    intro x _
    change loss v u + (v-u⁻¹)*(flatBend x-u) ≤ energy v x
    have q := logShift hv (bendPos x) pos
    change -energy v x + (v-u⁻¹)*(flatBend x-u) ≤ log (v*u)+1-v*u at q
    unfold loss
    linarith only [q]
  refine ⟨pos,le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ub p.le)⟩
  unfold F
  have tmp : Continuous (fun s => (v-u⁻¹)*(flatBend s-u)) := continuous_const.mul (bendCont.sub continuous_const)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (tmp.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (bendCont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
  have defu : (K:ℝ)*(∫ s in node K i..node K (i+1), flatBend s) = u := rfl
  rw [mul_add,←mul_assoc,width,one_mul,mul_left_comm (K:ℝ),mul_sub,defu,←mul_assoc,width,
    one_mul,sub_self,mul_zero,add_zero]

end
end TripleCount
#print axioms TripleCount.energyProfile
#print axioms TripleCount.cellEnergy
