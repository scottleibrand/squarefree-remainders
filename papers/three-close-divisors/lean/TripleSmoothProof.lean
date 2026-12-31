import TripleTangentShift
namespace TripleCount.Occupation
open Real MeasureTheory Set Tangent
noncomputable section

variable {v η : ℝ} {d : ℕ → ℝ}

def finalRate (v η c y : ℝ) := exp (-((v+η)*(y-c)))

lemma finalLaw (p : 0 ≤ η) (gap : η < v) (c : ℝ) :
    EndLaw v η (finalRate v η c) := by
  refine ⟨gap,p,fun _ => (exp_pos _).le,?_,?_⟩
  · intro x z _
    unfold finalRate
    rw [←exp_add,exp_le_exp]
    linarith
  · intro x z hz
    unfold finalRate
    rw [←exp_add,exp_le_exp]
    linarith only [mul_nonneg p hz]

theorem smoothProof (bar : Barrier v η (boundary d)) (sm : 4*η ≤ 1)
    (gap : η < v) (n : ℕ) (hd : ∀ i ≤ n, 0 < d i) :
    Smooth d n (v+η) (firstLoss η) := by
  let b := boundary d
  let V := finalRate v η (b n)
  have h : EndLaw v η V := finalLaw bar.small.le gap _
  have a := ((pastEnv b (b 0) h.up n).mult h.env).tail h.room (b n)
  have c := ((weightedEnv h.up b n).mult h.env).tail h.room (b n)
  have Vt (x : ℝ) : V (x+b n) = exp (-((v+η)*x)) := by simp [V,finalRate]
  have f (x) (hx : 0 ≤ x) :
      past b (b 0) n (x+b n) * V (x+b n) = tilt (v+η) (rows d mark n).1 x := by
    exact congrArg₂ (·*·) (shiftRows d hd x hx).1 (Vt x)
  have g (x) (hx : 0 ≤ x) :
      weightedPast b n (x+b n) * V (x+b n) = tilt (v+η) (rows d mark n).2 x := by
    exact congrArg₂ (·*·) (shiftRows d hd x hx).2 (Vt x)
  obtain ⟨fi,fe⟩ := shiftIntegral a f
  obtain ⟨gi,ge⟩ := shiftIntegral c g
  refine ⟨fi,gi,?_⟩
  rw [fe,ge]
  have m := firstBound h bar (b 0) n
  change first b (b 0) V (4*η) n ≤ firstLoss η * (1+max 0 (b 0-b 0))*Z b (b 0) V n at m
  rw [sub_self,max_self,add_zero,mul_one] at m
  exact (firstCompare h b n bar.small.le sm).trans m

def visitLoss (v η : ℝ) := firstLoss η * inflation (v+η/2) (η/4)

/-- The actual constrained walk, with the incoming likelihood, the area
charge and the hard endpoint. No conditional moment hypothesis remains. -/
theorem lowerVisits (bar : Barrier v η (boundary d)) (sm : 4*η ≤ 1)
    (gap : η < v) {n : ℕ} (steps : ∀ i ≤ n, 1 ≤ v*d i)
    (last : (d (n+1))⁻¹ = v) {H : ℝ} (ph : 1 ≤ H) :
    let A := paths d (n+1) (Icc H (2*H))
    (∫ x in A, charged d x * visits d x) ≤ visitLoss v η * weightIntegral d A := by
  have p := bar.small
  have hv := p.trans gap
  have hd (i) (hi : i ≤ n) : 0 < d i := by
    by_contra! h
    linarith [steps i hi,mul_nonpos_of_nonneg_of_nonpos hv.le h]
  have st (i) (hi : i ≤ n) : 1 ≤ (v+η/2)*d i := by
    nlinarith only [steps i hi,mul_pos p (hd i hi)]
  apply chargedVisits hv (by positivity : 0 < v+η/2) (by positivity : 0 < η/4)
    (firstPos p).le st last ph
  rw [show v+η/2+2*(η/4)=v+η by ring]
  exact smoothProof bar sm gap n hd
end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.lowerVisits
