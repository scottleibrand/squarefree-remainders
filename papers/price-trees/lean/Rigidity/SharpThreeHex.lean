import Rigidity.SharpThreeUpper
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Seven symbols in a rational linear image: 0, ±a, ±b, ±c, a+b+c=0.
The zero fibre has size ≤3. Every other fibre has size ≤2, because
three signed copies of the same nonzero value cannot sum to zero. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

def sharpThreeMass (f : Fin 7 → ℚ) (t : ℚ) : ℝ :=
  ∑ i, if t = f i then 1 / 7 else 0

private def pair (x t : ℚ) : ℝ :=
  (if t = x then 1/7 else 0) + (if t = -x then 1/7 else 0)

private theorem pos_pair (x t : ℚ) (ht : t ≠ 0) :
    pair x t ≤ 1 / 7 ∧ (pair x t = 0 ∨ x = t ∨ x = -t) := by
  unfold pair
  split <;> split
  · exfalso; apply ht; linarith
  · exact ⟨by norm_num,Or.inr (Or.inl (by linarith))⟩
  · exact ⟨by norm_num,Or.inr (Or.inr (by linarith))⟩
  exact ⟨by norm_num,Or.inl (by norm_num)⟩

theorem sharpThree_mass (a b c : ℚ) (hs : a+b+c = 0) (hn : ¬ (a=0 ∧ b=0 ∧ c=0)) (t : ℚ) :
    sharpThreeMass ![0,a,-a,b,-b,c,-c] t ≤ if t = 0 then 3/7 else 2/7 := by
  have h : sharpThreeMass ![0,a,-a,b,-b,c,-c] t =
      (if t = 0 then 1/7 else 0) + pair a t + pair b t + pair c t := by
    simp [sharpThreeMass,pair,Fin.sum_univ_succ,add_assoc]
    congr! 8
  rw [h]
  by_cases ht : t = 0
  · subst t
    by_cases ha : 0 = a
    · have hb : 0 ≠ b := fun e => hn ⟨ha.symm,e.symm,by linarith⟩
      have hc : 0 ≠ c := fun e => hn ⟨ha.symm,by linarith,e.symm⟩
      norm_num [pair,←ha,hb,hc,Ne.symm hb,Ne.symm hc]
    by_cases hb : 0 = b
    · have hc : 0 ≠ c := fun e => hn ⟨by linarith,hb.symm,e.symm⟩
      norm_num [pair,←hb,ha,hc,Ne.symm ha,Ne.symm hc]
    by_cases hc : 0 = c
    · norm_num [pair,←hc,ha,hb,Ne.symm ha,Ne.symm hb]
    norm_num [pair,ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc]
  simp only [ite_eq_right ht,zero_add]
  obtain ⟨ha,ea⟩ := pos_pair a t ht
  obtain ⟨hb,eb⟩ := pos_pair b t ht
  obtain ⟨hc,ec⟩ := pos_pair c t ht
  rcases ea with ea|ea
  · linarith
  rcases eb with eb|eb
  · linarith
  rcases ec with ec|ec
  · linarith
  exfalso
  apply ht
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rcases ec with ec|ec <;> linarith


private theorem mixed_strict :
    log (2/7) + (3/7)*(log (3/7) - log (2/7)) < -1 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 8/7 by norm_num)
  rw [log_div (by norm_num) (by norm_num),show (8:ℝ) = 2^3 by norm_num,log_pow] at h
  rw [log_div (by norm_num) (by norm_num),log_div (by norm_num) (by norm_num)]
  norm_num at h
  linarith [h,log_two_gt_d9,log_three_lt_d9]

/-- In particular this handles rational quotient maps whose image is
coarser than the tested equivalence relation. -/
theorem sharpThree_image_entropy {f : Fin 7 → ℚ} {Q : Fin 7 → Fin 7 → Prop}
    (hm : ∀ t, sharpThreeMass f t ≤ if t = 0 then (3:ℝ)/7 else 2/7)
    (hq : Equivalence Q) (href : ∀ i j, Q i j → f i = f j) :
    1 < partitionEntropy (fun _ => 1/7) Q := by
  let p : Fin 7 → ℝ := fun _ => 1/7
  let d := log (3/7) - log (2/7)
  have hd : 0 ≤ d := sub_nonneg.mpr (log_le_log (by norm_num) (by norm_num))
  have hu : (∑ i, p i) = 1 := by norm_num [p]
  have hi (i : Fin 7) : p i * log (blockMass p Q i) ≤
      p i * log (2/7) + (if (0:ℚ) = f i then 1/7 else 0) * d := by
    have hp : 0 < blockMass p Q i := blockMassPos p _ (fun _ => by norm_num [p]) hq i
    have hr : blockMass p Q i ≤ sharpThreeMass f (f i) := by
      unfold blockMass sharpThreeMass
      refine sum_le_sum fun j _ => ?_
      by_cases h : Q i j
      · rw [ite_eq_left h,ite_eq_left (href i j h)]
      rw [ite_eq_right h];split <;> norm_num
    have e := log_le_log hp (hr.trans (hm _))
    by_cases h : f i = 0
    · rw [ite_eq_left h] at e
      rw [ite_eq_left h.symm]
      unfold p d
      linarith
    rw [ite_eq_right h] at e
    rw [ite_eq_right (Ne.symm h),zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left e (by norm_num [p])
  have e := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [sum_add_distrib,←sum_mul,←sum_mul,hu,one_mul] at e
  have h0 := hm 0
  rw [ite_eq_left rfl] at h0
  have r := e.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right h0 hd))
  simpa [partitionEntropy,p] using neg_lt_neg (r.trans_lt mixed_strict)

end
end Rigidity
