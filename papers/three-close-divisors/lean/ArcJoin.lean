import ArcRoot

/-! Transfer the certified rate residual to the integration endpoint
and to the integral and logarithms at that endpoint. -/
noncomputable section
open Real Set
namespace AiryODE.Arc
open TripleEntropy

variable {x y v : ℝ}
theorem span_chord (a : x ∈ span) (b : y ∈ span) {f g : ℝ → ℝ}
    (d : ∀ {t}, t ∈ span → HasDerivAt f (g t) t) :
    ∃ t ∈ span, f x - f y = g t * (x-y) := by
  rcases lt_trichotomy x y with h|h|h
  · have r := between a b
    rw [uIcc_of_le h.le] at r
    obtain ⟨t,u,e⟩ := chord h (fun _ w => d (r w))
    exact ⟨t,r (Ioo_subset_Icc_self u),by linarith only [e]⟩
  · subst y
    exact ⟨x,a,by simp⟩
  · have r := between b a
    rw [uIcc_of_le h.le] at r
    obtain ⟨t,u,e⟩ := chord h (fun _ w => d (r w))
    exact ⟨t,r (Ioo_subset_Icc_self u),e⟩

theorem displacement (a : x ∈ span) (b : y ∈ span) : |x-y| ≤ 2*|shape x-shape y| := by
  obtain ⟨t,u,e⟩ := span_chord a b (g := fun t => -(1/(t*(t-1)))) dx
  obtain ⟨p,q⟩ := span_pos u
  have z : 1 ≤ 2*(1/(t*(t-1))) := by
    rw [← mul_div_assoc,le_div_iff₀ (mul_pos p q)]
    nlinarith only [u.2,mul_le_mul u.2 (show t-1 ≤ 1 by linarith [u.2]) q.le
      (by norm_num)]
  rw [e,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 1/(t*(t-1))),← mul_assoc]
  exact le_mul_of_one_le_left (abs_nonneg _) z

theorem lift_move (a : x ∈ span) (b : y ∈ span) : |lift x-lift y| ≤ 2*|x-y| := by
  obtain ⟨t,u,e⟩ := span_chord a b (g := fun t => 1/(t-1)) dlift
  have p := (span_pos u).2
  rw [e,abs_mul,abs_of_pos (by positivity : 0 < 1/(t-1))]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mpr (by linarith [u.1])) (abs_nonneg _)

theorem in_span (p : 0 < v) (e : equation v = 0) : TripleEntropy.join v ∈ span := by
  obtain ⟨l,h⟩ := join_range p e
  exact ⟨l.le, h.le.trans (by norm_num)⟩

theorem rate_floor (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    9/10 ≤ v ∧ 9/10 ≤ rate anchor :=
  ⟨le_trans (by norm_num [num,scale]) (root_band p h e).1,
   le_trans (by norm_num [num,scale]) rate_band.1⟩

theorem join_error (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    |TripleEntropy.join v-anchor| ≤ 36*eps := by
  have r := anchor_pos
  have w := displacement (in_span p e) span_anchor
  have d : shape (TripleEntropy.join v)-shape anchor =
      (rate anchor-v)/(v*rate anchor) := by
    rw [show shape (TripleEntropy.join v)=1/v from TripleEntropy.top p,
      show shape anchor=1/rate anchor from (one_div_one_div _).symm]
    field_simp
  rw [d,abs_div,abs_of_pos (mul_pos p r),abs_sub_comm (rate anchor)] at w
  have g : 1/2 ≤ v*rate anchor := by
    obtain ⟨u,t⟩ := rate_floor p h e
    linarith only [mul_le_mul u t (by norm_num) p.le]
  have z : |v-rate anchor|/(v*rate anchor) ≤ 18*eps := by
    rw [div_le_iff₀ (mul_pos p r)]
    linarith only [rate_error p h e,mul_le_mul_of_nonneg_left g eps_pos.le]
  linarith only [w,z]

theorem lift_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (lift (TripleEntropy.join v)) 130111326242636160956557282
      130111326242636160956571683 := by
  have d := lift_move (in_span p e) span_anchor
  exact logLift.shift (d.trans (mul_le_mul_of_nonneg_left (join_error p h e)
    (by norm_num))) _ _ (by norm_num [num,scale,eps])

theorem price_band (p : 0 < v) (h : v ≤ 1) (e : equation v = 0) :
    Band (primitive density (TripleEntropy.join v)) 60758469881071300239809438
      60758469881071300239872474 := by
  have d := price_move (in_span p e)
  exact price_anchor.shift (d.trans (mul_le_mul_of_nonneg_left (join_error p h e)
    (by norm_num))) _ _ (by norm_num [num,scale,eps])

#print axioms displacement
#print axioms join_error
#print axioms lift_band
#print axioms price_band
end AiryODE.Arc
