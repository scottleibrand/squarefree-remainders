import AiryTail
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The half-line profile starting at the last zero and estimates uniform in dilation. -/
noncomputable section
open Set Real
namespace AiryODE

def F (x : ℝ) := Ai.f (z+x)
def G (x : ℝ) := Ai.g (z+x)
def J (x : ℝ) := (z+x)*F x
def K (x : ℝ) := F x+(z+x)*G x

@[simp] theorem F0 : F 0 = 0 := by simp [F,at_zero]
theorem G0 : 0 < G 0 := by simpa [G] using at_zero_slope

theorem F_pos {x : ℝ} (h : 0 < x) : 0 < F x := right_pos (lt_add_of_pos_right _ h)
theorem F_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ F x := by
  rcases h.eq_or_lt with rfl|h
  · simp
  exact (F_pos h).le

theorem dF (x : ℝ) : HasDerivAt F (G x) x := by
  have h := (Ai.df (z+x)).comp x ((hasDerivAt_id' x).const_add z)
  rw [mul_one] at h
  exact h
theorem dG (x : ℝ) : HasDerivAt G (J x) x := by
  have h := (Ai.dg (z+x)).comp x ((hasDerivAt_id' x).const_add z)
  rw [mul_one] at h
  exact h
theorem dJ (x : ℝ) : HasDerivAt J (K x) x := by
  have h := ((hasDerivAt_id' x).const_add z).mul (dF x)
  rw [one_mul] at h
  exact h
@[fun_prop] theorem cF : Continuous F := continuous_iff_continuousAt.mpr
  fun x => (dF x).continuousAt
@[fun_prop] theorem cG : Continuous G := continuous_iff_continuousAt.mpr
  fun x => (dG x).continuousAt
@[fun_prop] theorem cJ : Continuous J := continuous_iff_continuousAt.mpr
  fun x => (dJ x).continuousAt
@[fun_prop] theorem cK : Continuous K := by unfold K; fun_prop

theorem near : ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t| ≤ δ →
    G 0/2 ≤ G t ∧ G t ≤ 2*G 0 := by
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp (cG.continuousAt (x := 0))
    (G 0/2) (by linarith [G0])
  refine ⟨r/2,by linarith,?_⟩
  intro t ht
  have p := h (show dist t 0 < r by rw [Real.dist_eq,sub_zero]; linarith)
  rw [Real.dist_eq,abs_lt] at p
  constructor <;> linarith [G0]

theorem continuation : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (-δ) 0, F t ≤ 0 := by
  obtain ⟨δ,hd,d⟩ := near
  refine ⟨δ,hd,?_⟩
  intro t ht
  rw [← F0]
  exact rise ht.2 (fun s _ => dF s)
    (fun s hs => le_trans (by linarith [G0]) (d s
      (abs_le.mpr ⟨ht.1.trans hs.1.le,by linarith [hs.2]⟩)).1)

theorem compact_bound {f : ℝ → ℝ} {a b : ℝ} (h : ContinuousOn f (Icc a b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc a b, f x ≤ C := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx => (le_abs_self (f x)).trans (by rw [← Real.norm_eq_abs]; exact (hm x hx).trans (le_max_left _ _))⟩

theorem compact_floor {a b : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Icc a b, c ≤ F x := by
  obtain ⟨M,hm,m⟩ := compact_bound (a := a) (b := b)
    (cF.continuousOn.inv₀ fun x hx => (F_pos (ha.trans_le hx.1)).ne')
  refine ⟨M⁻¹,by positivity,fun x hx => ?_⟩
  exact (inv_le_comm₀ hm (F_pos (ha.trans_le hx.1))).mpr (m x hx)

def Wt (x : ℝ) := 1+x+x*√x
@[fun_prop] theorem cWt : Continuous Wt := by unfold Wt; fun_prop
theorem Wt_one {x : ℝ} (h : 0 ≤ x) : 1 ≤ Wt x := by
  unfold Wt; linarith [mul_nonneg h (Real.sqrt_nonneg x)]
theorem Wt_pos {x : ℝ} (h : 0 ≤ x) : 0 < Wt x := zero_lt_one.trans_le (Wt_one h)
theorem Wt_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : Wt x ≤ Wt y := by
  unfold Wt
  exact add_le_add (by linarith) (mul_le_mul h (sqrt_le_sqrt h) (sqrt_nonneg _) (hx.trans h))
theorem Wt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Wt (x*y) ≤ Wt x * Wt y := by
  unfold Wt
  rw [Real.sqrt_mul hx]
  have a := mul_nonneg hx (sqrt_nonneg x)
  have b := mul_nonneg hy (sqrt_nonneg y)
  linarith only [a,b,hx,hy,mul_nonneg hx b, mul_nonneg hy a]

theorem log_bound : ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 0, t * |G t| ≤ C * Wt t * F t := by
  obtain ⟨δ,hδ,d⟩ := near
  obtain ⟨M,hM,m⟩ := compact_bound (a := δ) (b := 1-z)
    (f := fun x => x * |G x| / F x)
    ((continuous_id.mul cG.abs).continuousOn.div cF.continuousOn
      (fun x hx => (F_pos (hδ.trans_le hx.1)).ne'))
  let C := M+4
  have hc : 4 ≤ C := by unfold C; linarith
  refine ⟨C,by linarith,fun t ht => ?_⟩
  have hf := F_nonneg ht
  have hw : C * F t ≤ C * Wt t * F t :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (Wt_one ht)) hf
  rcases ht.eq_or_lt with rfl | ht
  · simp
  by_cases hh : t ≤ δ
  · have v := d t (by rw [abs_of_pos ht]; exact hh)
    obtain ⟨s,hs,e⟩ := chord ht (fun x _ => dF x)
    have u := d s (by rw [abs_of_pos hs.1]; exact hs.2.le.trans hh)
    rw [F0, sub_zero, sub_zero] at e
    rw [abs_of_nonneg (by linarith [G0] : 0 ≤ G t)]
    refine le_trans ?_ hw
    linarith only [e,mul_le_mul_of_nonneg_left
      (show G t ≤ 4*G s by linarith [u.1,v.2]) ht.le, mul_le_mul_of_nonneg_right hc hf]
  by_cases hh' : t ≤ 1-z
  · have v : t* |G t| ≤ M * F t :=
      (div_le_iff₀ (F_pos ht)).mp (m t ⟨(not_le.mp hh).le,hh'⟩)
    exact v.trans ((mul_le_mul_of_nonneg_right (by unfold C; linarith) hf).trans hw)
  · have v : |G t| ≤ (1+√t)*F t :=
      (vel_tail (x := z+t) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (sqrt_le_sqrt (by linarith [z_neg]))) hf)
    have a : t*(1+√t) ≤ C*Wt t := by
      have u := le_mul_of_one_le_left (Wt_pos ht.le).le (show 1 ≤ C by linarith)
      unfold Wt at u ⊢
      linarith
    exact (mul_le_mul_of_nonneg_left v ht.le).trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right a hf)

#print axioms continuation
#print axioms compact_floor
#print axioms log_bound
end AiryODE
