import Updates

/-! Uniform locality by a fixed-order perturbation, without
differentiating an integral of bonus derivatives. -/

namespace Ties
open Real Set
noncomputable section

/-- d is the current pressure difference. The prices in the common
tail are in increasing order, measured from the old insertion price.
Every prefix optimization is Lipschitz with the same constant W. -/
inductive CommonTail (W : ℝ) : ℝ → ℝ → List Update → ℝ → List Update → ℝ → Prop
  | stop {p d x y} (hd : 0 ≤ d) (hu : d ≤ W) : CommonTail W p d [] x [] y
  | step {p d x y us vs} (u v : Update) (hd : 0 ≤ d) (hu : d ≤ W)
      (same : u.t = v.t) (sort : p ≤ u.t)
      (next : CommonTail W u.t (d + (v.increment y - u.increment x))
        us (u.next x) vs (v.next y)) :
      CommonTail W p d (u::us) x (v::vs) y

theorem CommonTail.abel {W p d us x vs y}
    (e : CommonTail W p d us x vs y) (hp : 0 < p) :
    0 ≤ d/p + (height vs y - height us x) ∧
    d/p + (height vs y - height us x) ≤ W/p := by
  induction e with
  | stop hd hu =>
    simp only [height,sub_self,add_zero]
    exact ⟨div_nonneg hd hp.le,div_le_div_of_nonneg_right hu hp.le⟩
  | @step p d x y us vs u v hd hu same sort next ih =>
    obtain ⟨a,b⟩ := ih u.ht
    have e₁ := div_le_div_of_nonneg_left hd hp sort
    have e₂ := div_le_div_of_nonneg_left (sub_nonneg.mpr hu) hp sort
    rw [sub_div,sub_div] at e₂
    rw [add_div,sub_div] at a b
    rw [height,height,←same]
    constructor <;> linarith

/-- h is the increase in the distinguished price p. The paid term
at that position is bounded before treating the common suffix. -/
inductive Raise (p h : ℝ) : List Update → List Update → ℝ → Prop
  | before {us vs z} (u : Update) (rest : Raise p h us vs (u.next z)) :
      Raise p h (u::us) (u::vs) z
  | here {us vs z} (u v : Update) (old : u.t = p) (new : v.t = p+h)
      (lo : 0 ≤ v.increment z / v.t) (hi : v.increment z / v.t ≤ log 5)
      (rest : CommonTail (h*log 3) p (v.increment z - u.increment z)
        us (u.next z) vs (v.next z)) : Raise p h (u::us) (v::vs) z

theorem Raise.bound {p h : ℝ} {us vs z} (e : Raise p h us vs z)
    (hp : 0 < p) (hh : 0 ≤ h) :
    |height vs z - height us z| ≤ (log 5/p)*h := by
  induction e with
  | before u _ ih => rw [height,height,add_sub_add_left_eq_sub]; exact ih
  | @here us vs z u v old new lo hi rest =>
    have ⟨h₁,h₂⟩ := rest.abel hp
    have h₃ := mul_le_mul_of_nonneg_left hi (div_nonneg hh hp.le)
    have h₄ := mul_nonneg (div_nonneg hh hp.le) lo
    have h₅ := mul_le_mul_of_nonneg_left
      (log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≤5)) (div_nonneg hh hp.le)
    have eq : v.increment z / v.t = v.increment z / p - h/p*(v.increment z/v.t) := by
      rw [new]
      field_simp
      ring
    rw [height,height,old]
    rw [sub_div] at h₁ h₂
    have m₁ : h*log 3/p = h/p*log 3 := by ring
    have m₂ : log 5/p*h = h/p*log 5 := by ring
    rw [m₁] at h₂
    rw [m₂,abs_le]
    constructor <;> linarith

lemma drop_compare {us vs : List Update} {a b D : ℝ} (hab : a ≤ b)
    (h : ∀ z ∈ Icc a b, height us z - height vs z ≤ D) :
    drop vs a b ≤ exp D * drop us a b := by
  let f := fun z => exp D * finish us z - finish vs z
  have hd (z : ℝ) : HasDerivAt f
      (exp D * exp (-height us z) - exp (-height vs z)) z :=
    ((pressure_deriv us z).const_mul (exp D)).sub (pressure_deriv vs z)
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun z _ => (hd z).continuousAt.continuousWithinAt)
      (fun z _ => (hd z).hasDerivWithinAt)
    intro z hz
    apply sub_nonneg.mpr
    rw [←exp_add,exp_le_exp]
    linarith [h z (interior_subset hz)]
  have e := hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  unfold f at e
  unfold drop
  linarith

#print axioms Raise.bound
#print axioms drop_compare
end
end Ties
