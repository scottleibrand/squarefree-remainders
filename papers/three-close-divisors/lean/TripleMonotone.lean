import TripleSchedule
namespace TripleCount.Occupation
open Real Set MeasureTheory
noncomputable section

/-- Cross-multiplied conditional first moments. This also works when
one of the marginal densities vanishes. -/
def decreasing (f g : ℝ → ℝ) := ∀ x y, 0 ≤ x → x ≤ y → g y*f x ≤ g x*f y

lemma compare {A B : Set ℝ} {f g h k : ℝ → ℝ} (ma : MeasurableSet A)
    (mb : MeasurableSet B) (fa : IntegrableOn f A) (ga : IntegrableOn g A)
    (hb : IntegrableOn h B) (kb : IntegrableOn k B)
    (rel : ∀ x ∈ A, ∀ y ∈ B, k y*f x ≤ g x*h y) :
    (∫ y in B, k y) * (∫ x in A, f x) ≤ (∫ x in A, g x) * (∫ y in B, h y) := by
  rw [←integral_mul_const,←integral_const_mul]
  refine setIntegral_mono_on (kb.mul_const _) (hb.const_mul _) mb ?_
  intro y hy
  rw [←integral_const_mul,←integral_mul_const]
  exact setIntegral_mono_on (fa.const_mul _) (ga.mul_const _) ma (fun x hx => rel x hx y hy)

def ahead (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ u in Icc 0 (x+d), f u

lemma forward {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (dec : decreasing f g) (d : ℝ) : decreasing (ahead d f) (ahead d g) := by
  intro x y _ xy
  let A := Icc 0 (x+d)
  let C := Icc 0 (y+d)
  have sub : A ⊆ C := Icc_subset_Icc_right (by linarith)
  have fa : IntegrableOn f A := cf.integrableOn_Icc
  have ga : IntegrableOn g A := cg.integrableOn_Icc
  have fc : IntegrableOn f C := cf.integrableOn_Icc
  have gc : IntegrableOn g C := cg.integrableOn_Icc
  have ma : MeasurableSet A := measurableSet_Icc
  have mc : MeasurableSet C := measurableSet_Icc
  have q := compare (B:=C \ A) ma (mc.inter ma.compl) fa ga (fc.mono_set sdiff_subset)
    (gc.mono_set sdiff_subset) (by
      intro u hu v hv
      apply dec u v hu.1
      exact hu.2.trans (le_of_not_ge fun h => hv.2 ⟨hv.1.1,h⟩))
  rw [setIntegral_sdiff ma gc sub,setIntegral_sdiff ma fc sub] at q
  change (∫ v in C, g v)*(∫ u in A, f u) ≤ (∫ u in A, g u)*(∫ v in C, f v)
  linarith only [q]

lemma marked {f g w : ℝ → ℝ} (q : decreasing f g)
    (pf : ∀ x, 0 ≤ x → 0 ≤ f x) (a : AntitoneOn w (Ici 0)) :
    decreasing f (fun x => g x + f x*w x) := by
  intro x y hx xy
  have z := mul_le_mul_of_nonneg_left (a hx (hx.trans xy) xy)
    (mul_nonneg (pf x hx) (pf y (hx.trans xy)))
  linarith only [q x y hx xy,z]

theorem markStep {f g w : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (dec : decreasing f g) (pf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (a : AntitoneOn w (Ici 0)) (d : ℝ) :
    decreasing (ahead d f) (fun x => ahead d g x + ahead d f x*w x) := by
  apply marked (forward cf cg dec d) _ a
  intro x _
  exact setIntegral_nonneg measurableSet_Icc fun y hy => pf y hy.1

end
end TripleCount.Occupation
#print axioms TripleCount.Occupation.markStep
