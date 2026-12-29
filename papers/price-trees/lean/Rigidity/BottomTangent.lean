import Rigidity.ConvAtoms

/-! A conditional tangent estimate. Multiplying the probability of a
letter by any weight constant on a history gives its actual weighted
frequency. This allows the tangent at the coarser history to be used
at every finer one. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

section
variable {Ω ι : Type} [Fintype Ω] {q : Ω → ℝ} {R : Ω → Ω → Prop}

theorem bottom_atom_weight (hq : ∀ x, 0 ≤ q x) (hR : Equivalence R) (o : Ω → ι)
    (a : ι) (g : Ω → ℝ) (hg : ∀ x y, R x y → g x = g y) :
    (∑ x, q x * (g x * reverseAtom q R o x a)) =
      ∑ x, q x * (g x * (if o x = a then 1 else 0)) := by
  have sd (f : Ω → ℝ) (z : ℝ) : (∑ x, f x) / z = ∑ x, f x / z := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [reverseAtom,sd,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : o y = a
  · have h : (∑ x, q x * (g x * ((if R x y ∧ o y = a then q y else 0) / blockMass q R x))) =
        blockMass q R y * (g y * (q y / blockMass q R y)) := by
      conv_rhs => lhs; unfold blockMass
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : R x y
      · simp [hx,hR.symm hx,he,hg x y hx,blockMassEq q R hR hx]
      simp [hx,show ¬ R y x from fun hy => hx (hR.symm hy)]
    rw [h]
    rcases (hq y).eq_or_lt with hy|hy
    · simp [←hy]
    have hm : 0 < blockMass q R y := by
      apply sum_pos'
      · exact fun x _ => by split <;> simp [hq x]
      exact ⟨y,mem_univ _,by simp [hR.refl y,hy]⟩
    rw [mul_left_comm, mul_div_cancel₀ _ hm.ne']
    simp [he,mul_comm]
  simp [he]

theorem bottom_atom_const (hR : Equivalence R) (o : Ω → ι)
    {x y : Ω} (h : R x y) : reverseAtom q R o x = reverseAtom q R o y := by
  funext a
  have he (z) : R x z ↔ R y z := ⟨fun hz => hR.trans (hR.symm h) hz,fun hz => hR.trans h hz⟩
  simp [reverseAtom,blockMassEq q R hR h,he]

end

def bottomSlope (t : ℝ) : ℝ := log ((1-t)/2) - log t

theorem bottom_tangent {s t : ℝ} (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) :
    stepCredit (.bothFree s) ≤ stepCredit (.bothFree t) + bottomSlope t * (s - t) := by
  have h (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x * log y - x * log x ≤ y - x := by
    have u := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
    rw [log_div hy.ne' hx.ne',mul_sub,mul_sub,mul_div_cancel₀ _ hx.ne',mul_one] at u
    exact u
  unfold stepCredit bottomSlope
  linarith [h s t hs ht,h ((1-s)/2) ((1-t)/2) (by linarith) (by linarith)]


def atomSlope (r : Fin 3 → ℝ) : ℝ :=
  if log 2 < reverseEntropy r then bottomSlope (r 0) else 0

private theorem on_forced {f g : Prop} {r : Fin 3 → ℝ} (h : branchLaw f g r)
    (he : ¬ (f ∧ g)) :
    reverseEntropy r = (if f ∨ g then log 2 else 0) ∧ ((f ∨ g) → r 0 = 1/2) := by
  unfold branchLaw at h
  rw [ite_eq_right he] at h
  obtain ⟨hz, σ, hσ⟩ := h
  refine ⟨?_,hz⟩
  have ht : reverseEntropy r = stepCredit (if f ∨ g then .fair else .forced) := by
    rw [← step_entropy]
    unfold reverseEntropy
    simp_rw [hσ]
    congr 1
    exact Equiv.sum_comp σ (fun a =>
      let t := stepProb (if f ∨ g then .fair else .forced) a
      t * log t)
  rw [ht]
  split <;> rfl

theorem bottom_condition {f g f' g' : Prop} {r s : Fin 3 → ℝ}
    (hr : branchLaw f g r) (hs : branchLaw f' g' s)
    (hf' : f' ∨ g') (he : f ∧ g → f' ∧ g') (he' : f' ∧ g' → f ∨ g)
    (hz : Prop) (hzero : hz → (f ↔ f') ∧ (g ↔ g'))
    (hnon : ¬hz → ¬ (f ∧ g)) (hforce : ¬hz → f ∨ g → f' ∧ g') :
    reverseEntropy r + log 2 / 2 * (1 - if hz then 1 else 0) ≤
      reverseEntropy s + atomSlope s * (r 0 - s 0) := by
  have pos : 0 < log 2 := log_pos (by norm_num)
  by_cases hc : f' ∧ g'
  · unfold branchLaw at hs
    rw [ite_eq_left hc] at hs
    obtain ⟨t,ht,ht',rfl⟩ := hs
    have hi := (bothFree_bounds ht ht').1
    unfold atomSlope
    rw [step_entropy,ite_eq_left (show log 2 < stepCredit (.bothFree t) by linarith)]
    by_cases hb : f ∧ g
    · have ho : hz := by_contradiction fun h => hnon h hb
      unfold branchLaw at hr
      rw [ite_eq_left hb] at hr
      obtain ⟨a,ha,ha',rfl⟩ := hr
      rw [step_entropy,ite_eq_left ho,sub_self,mul_zero,add_zero]
      exact bottom_tangent (s := a) (t := t) (by linarith) (by linarith) (by linarith) (by linarith)
    have ho : ¬hz := fun h => hb ⟨(hzero h).1.mpr hc.1,(hzero h).2.mpr hc.2⟩
    obtain ⟨hu,hv⟩ := on_forced hr hb
    rw [hu,ite_eq_left (he' hc),hv (he' hc),ite_eq_right ho]
    have htan := bottom_tangent (s := 1/2) (t := t) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
    change log 2 + log 2 / 2 * (1 - 0) ≤ stepCredit (.bothFree t) + bottomSlope t * (1/2 - t)
    linarith [(bothFree_bounds (t := 1/2) (by norm_num) le_rfl).1]
  have hs' := (on_forced hs hc).1
  rw [ite_eq_left hf'] at hs'
  unfold atomSlope
  rw [hs',ite_eq_right (lt_irrefl _),zero_mul,add_zero,(on_forced hr (mt he hc)).1]
  by_cases hh : f ∨ g
  · have ho : hz := by
      by_contra h
      exact hc (hforce h hh)
    simp [hh,ho]
  rw [ite_eq_right hh]
  split <;> linarith
end
end Rigidity
