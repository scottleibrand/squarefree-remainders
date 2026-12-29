import Rigidity.LowerOrderKernel
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {E S : X → X → Prop} {u V a : X → ℝ}

namespace LowerOrderKernel
variable (K : LowerOrderKernel E S u V)

theorem baseMass (a : X → ℝ) (x : X) :
    blockMass (K.update a) E x = blockMass a E x := by
  simpa only [blockMass,mul_ite,mul_one,mul_zero] using K.match_sum a
    (fun y => if E x y then 1 else 0) (fun y z h => by
      have he : E x y ↔ E x z := ⟨fun g => K.base.trans g h,
        fun g => K.base.trans g (K.base.symm h)⟩
      simp [he])

theorem updateMass (a : X → ℝ) (x : X) :
    blockMass (K.update a) S x = blockMass a E x * K.w x (K.c x) := by
  rw [← K.mixed a x,pressMixed,blockMass,update,
    ←sum_fiberwise univ K.F (fun b => if S x (K.F b) then K.law a b else 0)]
  refine sum_congr rfl fun y _ => ?_
  rw [finitePush,ite_sum_zero]
  refine sum_congr rfl fun b hb => ?_
  rw [(mem_filter.mp hb).2]

theorem balance (ha : a ∈ probVectors X) :
    (∑ x, a x * (log (blockMass a S x) -
      log (pressMixed (K.law a) (fun y b => S y (K.F b)) x))) =
        (∑ x, a x * V x) - (partitionEntropy a S - partitionEntropy a E + ∑ x, a x * u x) := by
  unfold partitionEntropy
  simp only [sub_neg_eq_add,neg_add_eq_sub,sub_add_eq_sub_sub,← sum_sub_distrib,← sum_add_distrib]
  have he (x : X) : a x * (log (blockMass a S x) -
      log (pressMixed (K.law a) (fun y b => S y (K.F b)) x)) =
      a x*V x + a x*log (blockMass a S x) - a x*log (blockMass a E x) - a x*u x := by
    by_cases hx : a x = 0
    · simp [hx]
    rw [K.mixed,log_mul (pressBlock_pos ha.1 K.base hx).ne' (K.strict _).ne',K.pay]
    ring
  simp_rw [he]
  simp only [sum_sub_distrib,sum_add_distrib]
  ring

include K in
theorem upper (ha : a ∈ probVectors X) :
    partitionEntropy a S - partitionEntropy a E + ∑ x, a x*u x ≤ ∑ x, a x*V x := by
  have h := pressLogBound ha.1 K.fine (fun y b => S y (K.F b)) (K.lawProb ha).1
    (fun _ _ h _ h' => K.fine.trans h (K.fine.symm h')) (fun x hx => by
      rw [K.mixed]
      exact mul_pos (pressBlock_pos ha.1 K.base hx) (K.strict _))
  rw [ha.2,(K.lawProb ha).2,sub_self,K.balance ha] at h
  exact sub_nonneg.mp h

theorem attain (ha : a ∈ probVectors X) :
    partitionEntropy (K.update a) S - partitionEntropy (K.update a) E +
      ∑ x, K.update a x * u x = ∑ x, a x * V x := by
  have h := K.balance (K.legal ha)
  simp only [K.mixed,K.updateMass,K.baseMass,sub_self,mul_zero,sum_const_zero,
    K.match_sum a V K.value] at h
  exact (sub_eq_zero.mp h.symm).symm

end LowerOrderKernel

end
end Rigidity
