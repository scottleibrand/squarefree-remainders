import Rigidity.PressGibbs
import Rigidity.Mirror

/-! Moving an event into a smaller one by a map that reflects
equivalence classes strictly raises entropy for a small perturbation.
The argument includes vacant target classes and uses no differentiability. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]
    {q : X → ℝ} {Q : X → X → Prop} {t : ℝ} {F : X → X} {A B : X → Prop}

private theorem move_prob (F : X → X) (hq : q ∈ probVectors X) :
    finitePush F q ∈ probVectors X :=
  ⟨fun _ => sum_nonneg fun x _ => hq.1 x, (sum_fiberwise univ F q).trans hq.2⟩

def eventMass (q : X → ℝ) (A : X → Prop) : ℝ := ∑ x, if A x then q x else 0

def transportLaw (q : X → ℝ) (F : X → X) (t : ℝ) :=
  fun x => (1-t) * q x + t * finitePush F q x

theorem transport_sum (q : X → ℝ) (F : X → X) (t : ℝ) (g : X → ℝ) :
    ∑ x, transportLaw q F t x * g x =
      (1-t) * ∑ x, q x * g x + t * ∑ x, q x * g (F x) := by
  simp only [transportLaw,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  congr 2
  rw [← sum_fiberwise univ F (fun x => q x * g (F x))]
  refine sum_congr rfl fun y _ => ?_
  unfold finitePush
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

theorem transportLaw_prob (hq : q ∈ probVectors X) (ht : 0 < t) (ht' : t < 1) (F : X → X) :
    transportLaw q F t ∈ probVectors X := by
  have h := move_prob F hq
  refine ⟨fun x => add_nonneg (mul_nonneg (sub_nonneg.mpr ht'.le) (hq.1 x))
    (mul_nonneg ht.le (h.1 x)),?_⟩
  simp only [transportLaw,sum_add_distrib,← mul_sum,h.2,hq.2]
  ring

theorem transport_small_ratio {c : ℝ} (hc : 0 < c) (hc' : c ≤ 2)
    (hq : q ∈ probVectors X) (hl : c * eventMass q B < eventMass q A)
    (F : X → X) : ∃ t, 0 < t ∧ t < 1 ∧
      c * eventMass (transportLaw q F t) B < (1-t) * eventMass q A := by
  have hA : eventMass q A ≤ 1 := by
    rw [← hq.2]
    exact sum_le_sum fun x _ => by split <;> simp [hq.1 x]
  have hB : 0 ≤ eventMass q B := sum_nonneg fun x _ => by split <;> simp [hq.1 x]
  have hB' := mul_nonneg hc.le hB
  let t := (eventMass q A - c * eventMass q B)/4
  have ht : 0 < t := by unfold t; linarith
  refine ⟨t,ht,by unfold t; linarith,?_⟩
  have hb := move_prob F hq
  have he : eventMass (transportLaw q F t) B ≤ eventMass q B + t := by
    calc
      _ ≤ ∑ x, ((if B x then q x else 0) + t * finitePush F q x) := by
        refine sum_le_sum fun x _ => ?_
        unfold transportLaw
        by_cases hx : B x
        · rw [ite_eq_left hx,ite_eq_left hx]
          linarith [mul_nonneg ht.le (hq.1 x)]
        simp [hx,mul_nonneg ht.le (hb.1 x)]
      _ = _ := by rw [sum_add_distrib,← mul_sum,hb.2,mul_one]; rfl
  have hd : 4*t = eventMass q A - c * eventMass q B := by unfold t; ring
  linarith [mul_le_of_le_one_right ht.le hA,mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_right hc' ht.le]

theorem transport_small (hq : q ∈ probVectors X) (hl : eventMass q B < eventMass q A)
    (F : X → X) : ∃ t, 0 < t ∧ t < 1 ∧
      eventMass (transportLaw q F t) B < (1-t) * eventMass q A := by
  simpa only [one_mul] using transport_small_ratio (c := 1) (A := A) (B := B)
    (by norm_num) (by norm_num) hq (by simpa using hl) F


private theorem transport_log {c : ℝ} (hc : 0 < c) (hq : q ∈ probVectors X) (hQ : Equivalence Q)
    (ht : 0 < t) (ht' : t < 1) (hF : ∀ x, ¬ A x → F x = x)
    (hmap : ∀ x, A x → ∀ y, Q (F x) y → B y)
    (hinj : ∀ x, A x → ∀ y, A y → Q (F x) (F y) → Q x y)
    (hsmall : c * eventMass (transportLaw q F t) B < (1-t) * eventMass q A) :
    let r := transportLaw q F t
    0 < ∑ x, q x * (log (blockMass r Q x) - log (blockMass r Q (F x)) - if A x then log c else 0) := by
  let r := transportLaw q F t
  have hr := transportLaw_prob hq ht ht' F
  let μ x := if A x then (1-t) * q x else 0
  let ν x := if B x then c * r x else 0
  let R := fun x y => A x ∧ Q (F x) y
  have hμ (x) : 0 ≤ μ x := by
    unfold μ; split
    · exact mul_nonneg (sub_nonneg.mpr ht'.le) (hq.1 x)
    exact le_rfl
  have hν (x) : 0 ≤ ν x := by unfold ν; split; exact mul_nonneg hc.le (hr.1 _); exact le_rfl
  have hle (x) : μ x ≤ r x := by
    unfold μ
    split
    · exact le_add_of_nonneg_right (mul_nonneg ht.le ((move_prob F hq).1 _))
    exact hr.1 _
  have pos (x) (hx : μ x ≠ 0) : A x ∧ 0 < q x := by
    unfold μ at hx
    split at hx
    · exact ⟨‹A x›,lt_of_le_of_ne (hq.1 x) (Ne.symm (right_ne_zero_of_mul hx))⟩
    contradiction
  have eq (x) (hx : A x) : pressMixed ν R x = c * blockMass r Q (F x) := by
    rw [blockMass,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : Q (F x) y
    · simp [R,hx,h,ν,hmap x hx y h]
    simp [R,h]
  have hpos (x) (hx : μ x ≠ 0) : 0 < pressMixed ν R x := by
    rw [eq x (pos x hx).1]
    have hfx : 0 < finitePush F q (F x) := by
      exact sum_pos' (fun y _ => hq.1 _) ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩,(pos x hx).2⟩
    have hpr : 0 < r (F x) := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht'.le) (hq.1 _)) (mul_pos ht hfx)
    exact mul_pos hc (pressBlock_pos hr.1 hQ hpr.ne')
  have hlow := pressLogBound hμ hQ R hν
    (fun _ x hx y hy => hinj _ hx.1 _ hy.1 (hQ.trans hx.2 (hQ.symm hy.2))) hpos
  have hstrict : ∑ x, ν x < ∑ x, μ x := by
    unfold eventMass at hsmall
    rw [mul_sum,mul_sum] at hsmall
    simpa only [ν,μ,r,mul_ite,mul_zero] using hsmall
  have hgt := lt_of_lt_of_le (sub_pos.mpr hstrict) hlow
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr ht'.le)
  rw [mul_sum]
  refine lt_of_lt_of_le hgt (sum_le_sum ?_)
  intro x _
  by_cases hx : μ x = 0
  · by_cases e : A x
    · rw [show μ x = (1-t)*q x by simp [μ,e]] at hx
      rw [← mul_assoc,hx,show μ x = 0 by simp [μ,e,hx],zero_mul,zero_mul]
    simp [hx,hF x e,e]
  rw [eq x (pos x hx).1,← mul_assoc,← show μ x = (1-t)*q x by simp [μ,(pos x hx).1]]
  apply mul_le_mul_of_nonneg_left _ (hμ x)
  have ht' := hpos x hx
  rw [eq x (pos x hx).1] at ht'
  rw [ite_eq_left (pos x hx).1,log_mul hc.ne' (pos_of_mul_pos_right ht' hc.le).ne',
    add_comm (log c),← sub_add_eq_sub_sub]
  apply sub_le_sub _ le_rfl
  apply log_le_log (pressBlock_pos hμ hQ hx)
  refine sum_le_sum fun y _ => ?_
  split
  · exact hle _
  exact le_rfl


theorem transport_entropy (hq : q ∈ probVectors X) (hQ : Equivalence Q)
    (ht : 0 < t) (ht' : t < 1) (F : X → X) :
    let r := transportLaw q F t
    t * (∑ x, q x * (log (blockMass r Q x) - log (blockMass r Q (F x)))) ≤
      partitionEntropy r Q - partitionEntropy q Q := by
  let r := transportLaw q F t
  have hr := transportLaw_prob hq ht ht' F
  have hpos (x) (hx : q x ≠ 0) : 0 < blockMass r Q x := by
    have hpr : 0 < r x := add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr ht') (lt_of_le_of_ne (hq.1 x) (Ne.symm hx)))
      (mul_nonneg ht.le ((move_prob F hq).1 _))
    exact pressBlock_pos hr.1 hQ hpr.ne'
  have h := pressKL_nonneg hq hr hQ hpos
  unfold pressKL at h
  simp only [mul_sub,sum_sub_distrib] at h
  change t * (∑ x, q x * (log (blockMass r Q x) - log (blockMass r Q (F x)))) ≤
    partitionEntropy r Q - partitionEntropy q Q
  simp only [mul_sub,sum_sub_distrib,partitionEntropy]
  have e := transport_sum q F t (fun x => log (blockMass r Q x))
  change ∑ x, r x * log (blockMass r Q x) = _ at e
  rw [e]
  linarith

theorem transport_improves_ratio {c : ℝ} (hc : 0 < c) (hq : q ∈ probVectors X)
    (hQ : Equivalence Q) (ht : 0 < t) (ht' : t < 1) (hF : ∀ x, ¬ A x → F x = x)
    (hmap : ∀ x, A x → ∀ y, Q (F x) y → B y)
    (hinj : ∀ x, A x → ∀ y, A y → Q (F x) (F y) → Q x y)
    (hsmall : c * eventMass (transportLaw q F t) B < (1-t) * eventMass q A) :
    t * (eventMass q A * log c) <
      partitionEntropy (transportLaw q F t) Q - partitionEntropy q Q := by
  have h := transport_log hc hq hQ ht ht' hF hmap hinj hsmall
  have he (x) : q x * (if A x then log c else 0) = (if A x then q x else 0) * log c := by
    split <;> simp
  simp only [mul_sub,he,sum_sub_distrib,← sum_mul] at h
  have h' := transport_entropy hq hQ ht ht' F
  simp only [mul_sub,sum_sub_distrib] at h'
  unfold eventMass
  linarith [mul_pos ht h]

theorem transport_improves (hq : q ∈ probVectors X) (hQ : Equivalence Q)
    (ht : 0 < t) (ht' : t < 1) (hF : ∀ x, ¬ A x → F x = x)
    (hmap : ∀ x, A x → ∀ y, Q (F x) y → B y)
    (hinj : ∀ x, A x → ∀ y, A y → Q (F x) (F y) → Q x y)
    (hsmall : eventMass (transportLaw q F t) B < (1-t) * eventMass q A) :
    partitionEntropy q Q < partitionEntropy (transportLaw q F t) Q :=
  by
    have h := transport_log (c := 1) zero_lt_one hq hQ ht ht' hF hmap hinj (by simpa using hsmall)
    simp only [log_one,ite_self,sub_zero] at h
    exact sub_pos.mp ((mul_pos ht h).trans_le (transport_entropy hq hQ ht ht' F))

theorem transport_later (hq : q ∈ probVectors X) (hQ : Equivalence Q)
    (ht : 0 < t) (ht' : t < 1) (hF : ∀ x, Q x (F x)) :
    partitionEntropy q Q ≤ partitionEntropy (transportLaw q F t) Q := by
  have h := transport_entropy hq hQ ht ht' F
  simp only [← fun x => blockMassEq (transportLaw q F t) Q hQ (hF x),sub_self,
    mul_zero,sum_const_zero] at h
  exact sub_nonneg.mp h

end
end Rigidity
