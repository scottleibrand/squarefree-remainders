import Rigidity.PressureGame

namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} (L : SplitRows k) (v : Slot k)

private def threePatterns (i : Fin 3) (u : Fin k) : Bool :=
  if i = 0 then false else if i = 1 then L.bit u v else !(L.bit u v)

private def threeMass (_ : Fin 3) : ℝ := 1/3

private theorem three_total : ∑ i, threeMass i = 1 := by
  norm_num [threeMass]

private theorem three_letters (a b : Fin 3) :
    splitLetter L v (threePatterns L v a) = splitLetter L v (threePatterns L v b) ↔ a = b := by
  fin_cases a <;> fin_cases b <;>
    norm_num [threePatterns,splitLetter,liftBits,L.first,L.second]

private theorem off_three (i : Slot k) (hi : i ≠ v) (a : Fin 3) :
    splitLetter L i (threePatterns L v a) = 0 := by
  simp [splitLetter,liftBits,threePatterns,L.off i v hi.symm]

private theorem three_law :
    finitePush (threePatterns L v) threeMass ∈ splitLaws L (k-1) := by
  refine ⟨⟨fun x => sum_nonneg fun i _ => by unfold threeMass; positivity,?_⟩,?_⟩
  · unfold finitePush
    rw [← three_total]
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_eq_single_of_mem (threePatterns L v i) (mem_univ _)]
    · simp
    · intro y _ hy; simp [hy.symm]
  · intro x h
    exact (h (fun i hi => False.elim (i.isLt.not_ge hi))).elim

private theorem three_gradient (i : Slot k) :
    splitGradient L (k-1) 1 (finitePush (threePatterns L v) threeMass) i =
      if i = v then log 3 else 0 := by
  unfold splitGradient
  rw [ite_eq_left i.isLt,partitionEntropy_push,partitionEntropy_push]
  by_cases h : i = v
  · subst i
    have e (a b : Fin 3) : splitLater L (k-1) 1 v (threePatterns L v a)
        (threePatterns L v b) := by
      intro i _ hi
      have h : i ≠ v := (show v < i from hi).ne'
      rw [off_three L v i h,off_three L v i h]
    simp only [e,three_letters,and_true,ite_true]
    norm_num [partitionEntropy,blockMass,threeMass,Fin.sum_univ_succ]
    simp [one_div]
  · simp [off_three L v i h,h]

theorem splitPressure_slot (p : Prices k) : p v * log 3 ≤ splitPressure L (k-1) p := by
  have e := splitPressure_ge L (k-1) p 1 (three_law L v)
  simpa only [three_gradient L v,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] using e

theorem splitPressure_full (L : SplitRows k) (hk : 2 ≤ k) {p : Prices k}
    (hp : p ∈ conePrices L) : 1 / ((k-1:ℕ):ℝ) ≤ splitPressure L (k-1) p := by
  have ht : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  rw [div_le_iff₀ ht,mul_comm]
  have e : ∑ v, p v ≤ ∑ _v : Slot k, splitPressure L (k-1) p :=
    sum_le_sum fun v _ => le_trans
      (le_mul_of_one_le_right (hp.1.1 v) (by linarith [Real.log_three_gt_d9]))
      (splitPressure_slot L v p)
  simpa [hp.1.2,Slot] using e

end
end Rigidity
