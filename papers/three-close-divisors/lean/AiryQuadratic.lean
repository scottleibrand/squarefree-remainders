import AiryMiddle
import AiryPass

/-! Pair the two decaying tests with the actual middle product. -/
noncomputable section
open Real Set MeasureTheory
namespace AiryODE.Smoothing
variable {ρ : Measure ℝ} {h c C D : ℝ} {f g : ℝ → ℝ}

theorem Bound.square (a : Bound h 0 c C f) (zero : ∀ x < 0, f x = 0)
    (grid : Grid ρ) (hp : 0 < c*h) (hu : c*h ≤ 1) :
    ∃ i : MemLp f 2 ρ, ‖i.toLp f‖ ≤ 2*(C/√(c*h)) := by
  let K := C/√(c*h)
  have kn : 0 ≤ K := div_nonneg a.Cnn (sqrt_nonneg _)
  have q (x : ℝ) : f x ≤ K*aux (c*h) 1 x := by
    rcases le_or_gt 0 x with hx|hx
    · refine (a.le x hx).trans_eq ?_
      rw [ramp_end,aux,cut_right hx,show gauge (c^2) (h*x) = gauge 1 (c*h*x) by
        unfold gauge;ring_nf]
      unfold K
      rw [← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
    · simp [zero x hx,aux_zero _ _ x hx]
  have p (x : ℝ) : f x^2 ≤ K^2 * aux (c*h) 1 x^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (a.nn x) (q x) 2
  have e := aux_sq grid le_rfl hp hu
  have iw := e.1.const_mul (K^2)
  have i : Integrable (fun x => f x^2) ρ := by
    refine iw.mono' (a.meas.pow_const _).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact p x
  refine ⟨(memLp_two_iff_integrable_sq a.meas.aestronglyMeasurable).mpr i,?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) kn)
  rw [square_pair]
  refine (integral_mono i iw p).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left e.2 (sq_nonneg _)).trans_eq (by unfold K;ring)

theorem Bound.inflate (a : Bound h 1 0 C f) (cp : 0 < c) (cl : c ≤ 1) :
    Bound h c 0 (C/c^2) f := by
  refine ⟨a.meas,a.nn,div_nonneg a.Cnn (sq_nonneg _),?_⟩
  intro t ht
  refine (a.le _ ht).trans ?_
  rw [ramp_start,ramp_start,div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ a.Cnn
  unfold poly
  nlinarith

#print axioms Bound.square
end AiryODE.Smoothing

namespace AiryODE.Smoothing
variable {X : Type*} [MeasurableSpace X] {ρ : Measure ℝ}
  [IsLocallyFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop]
  {m : Model ρ X} {α A u v M h c C D T : ℝ} {k n : ℕ} {f g : ℝ → ℝ}

def amount (C A h c : ℝ) (k : ℕ) := 2*(C/c^2*grow A h k*grow A h k/√(c*h))

theorem amount_nn (hc : 0 ≤ C) (A h c : ℝ) (k : ℕ) : 0 ≤ amount C A h c k := by
  unfold amount grow
  positivity

theorem Phase.combine (p : Phase u h c k) (ha : 0 < α) (hA : 0 < A)
    (hu : 0 < u) (hv : 0 < v) (hm : 0 ≤ M) (hs : h ≤ 1)
    (a : Bound h 1 0 C f) (b : Bound h 1 0 D g)
    (j : ℕ → Jump m α A u v M) (i : ℕ) (ht : n*h^3 ≤ T) :
    let w := Jump.path j h g i (k+k+(n+(k+k)))
    Integrable (fun x => f x*w x) ρ ∧
      (∫ x, f x*w x ∂ρ) ≤ amount C A h c k *
        (exp (debit α A v M T - h^2*Jump.bill j (i+(k+k)) n) * amount D A h c k) := by
  let t := i+(k+k)
  obtain ⟨l,bl,mv,zl⟩ := p.start ha hu (a.inflate p.pos p.le) j i
  let r := Jump.path j h g (t+n) (k+k)
  obtain ⟨br,zr⟩ := p.finish ha hu (b.inflate p.pos p.le) j (t+n)
  have cp := mul_pos p.pos p.height
  have cl := (mul_le_of_le_one_left p.height.le p.le).trans hs
  obtain ⟨il,nl⟩ := bl.square zl m.grid cp cl
  obtain ⟨ir,nr⟩ := br.square zr m.grid cp cl
  obtain ⟨iw,cost⟩ := middle ha hA hu hv hm p.height hs j t ht br.meas il ir
  obtain ⟨q,e⟩ := mv _ (Jump.path_meas j br.meas h t n) (Jump.path_nn j br.nn h t n) iw
  dsimp only
  rw [Jump.path_add j h g i (k+k),Jump.path_add j h g (i+(k+k)) n]
  refine ⟨q,e.trans_le (cost.trans ?_)⟩
  exact mul_le_mul nl (mul_le_mul_of_nonneg_left nr (exp_pos _).le)
    (mul_nonneg (exp_pos _).le (norm_nonneg _)) (amount_nn a.Cnn _ _ _ _)

#print axioms Phase.combine
end AiryODE.Smoothing
