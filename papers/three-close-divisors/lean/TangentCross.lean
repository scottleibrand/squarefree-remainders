import TangentTail
namespace Tangent
open MeasureTheory Real Set Filter
noncomputable section

/-- The ratio decreases. This formulation works with a vanishing
numerator and does not divide by a small normalizer. -/
def Falls (f g : ℝ → ℝ) := ∀ x y, 0 ≤ x → x ≤ y → f y * g x ≤ f x * g y

variable {f g : ℝ → ℝ}

lemma massMono (nf : ∀ x, 0 ≤ f x) {A B : Set ℝ} (hb : IntegrableOn f B)
    (h : A ⊆ B) : (∫ x in A, f x) ≤ ∫ x in B, f x :=
  setIntegral_mono_set hb (Eventually.of_forall nf) (Eventually.of_forall h)

lemma tailMono (nf : ∀ x, 0 ≤ f x) (hf : ∀ a, IntegrableOn f (Ioi a)) {x y : ℝ}
    (h : x ≤ y) : (∫ t in Ioi y, f t) ≤ ∫ t in Ioi x, f t :=
  massMono nf (hf _) (Ioi_subset_Ioi h)

lemma compareParts (h : Falls f g) {A B : Set ℝ} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (fa : IntegrableOn f A) (ga : IntegrableOn g A)
    (fb : IntegrableOn f B) (gb : IntegrableOn g B)
    (before : ∀ x ∈ A, ∀ y ∈ B, 0 ≤ x ∧ x ≤ y) :
    (∫ y in B, f y) * (∫ x in A, g x) ≤ (∫ x in A, f x) * ∫ y in B, g y := by
  rw [← integral_const_mul,← integral_mul_const]
  apply setIntegral_mono_on (ga.const_mul _) (fa.mul_const _) ma
  intro x hx
  rw [← integral_mul_const,← integral_const_mul]
  apply setIntegral_mono_on (fb.mul_const _) (gb.const_mul _) mb
  intro y hy
  exact h x y (before x hx y hy).1 (before x hx y hy).2

lemma splitPrefix {a x y : ℝ} (ax : a ≤ x) (xy : x ≤ y)
    (hf : ∀ a b, IntegrableOn f (Ioc a b)) :
    (∫ t in Ioc a y, f t) = (∫ t in Ioc a x, f t) + ∫ t in Ioc x y, f t := by
  rw [← Ioc_union_Ioc_eq_Ioc ax xy]
  exact setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left ..).trans (le_max_right ..)))
    measurableSet_Ioc (hf ..) (hf ..)

theorem leftFalls (h : Falls f g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hf : ∀ a b, IntegrableOn f (Ioc a b)) (hg : ∀ a b, IntegrableOn g (Ioc a b))
    {a : ℝ} (ha : a ≤ 0) :
    Falls (fun x => ∫ t in Ioc a x, f t) (fun x => ∫ t in Ioc 0 x, g t) := by
  intro x y hx hy
  dsimp only
  have c := compareParts h measurableSet_Ioc measurableSet_Ioc
    (hf 0 x) (hg 0 x) (hf x y) (hg x y) (fun _ u _ v => ⟨u.1.le,u.2.trans v.1.le⟩)
  have ng' := setIntegral_nonneg (f:=g) (s:=Ioc x y) (μ:=volume) measurableSet_Ioc
    (fun z hz => ng _ (hx.trans hz.1.le))
  have z := c.trans (mul_le_mul_of_nonneg_right
    (massMono nf (hf a x) (Ioc_subset_Ioc ha le_rfl)) ng')
  rw [splitPrefix (ha.trans hx) hy hf,splitPrefix hx hy hg]
  linarith

theorem tailFalls (h : Falls f g)
    (hf : ∀ a, IntegrableOn f (Ioi a)) (hg : ∀ a, IntegrableOn g (Ioi a)) :
    Falls (fun x => ∫ t in Ioi x, f t) (fun x => ∫ t in Ioi x, g t) := by
  intro x y hx hy
  dsimp only
  have c := compareParts h measurableSet_Ioc measurableSet_Ioi
    ((hf x).mono_set (show Ioc x y ⊆ Ioi x from Ioc_subset_Ioi_self))
    ((hg x).mono_set Ioc_subset_Ioi_self)
    (hf y) (hg y) (fun _ u _ v => ⟨hx.trans u.1.le,u.2.trans (le_of_lt v)⟩)
  rw [tailSplit hy (hf x),tailSplit hy (hg x)]
  linarith

theorem rightFalls (h : Falls f g) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (hf : ∀ a, IntegrableOn f (Ioi a)) (hg : ∀ a, IntegrableOn g (Ioi a))
    {a : ℝ} (ha : a ≤ 0) (d : ℝ) :
    Falls (fun x => ∫ t in Ioi (max a (x-d)), f t)
      (fun x => ∫ t in Ioi (max 0 (x-d)), g t) := by
  intro x y _ hxy
  dsimp only
  have n (c) := setIntegral_nonneg (f:=g) (s:=Ioi c) (μ:=volume)
    measurableSet_Ioi (fun t _ => ng t)
  by_cases z : y-d ≤ 0
  · rw [max_eq_left z,max_eq_left (by linarith : x-d ≤ 0)]
    exact mul_le_mul_of_nonneg_right (tailMono nf hf (by gcongr)) (n _)
  · have c := tailFalls h hf hg _ _ (le_max_left (0:ℝ) (x-d)) (max_le_max le_rfl
      (sub_le_sub_right hxy d))
    dsimp only at c
    rw [max_eq_right (not_le.mp z).le] at c
    rw [max_eq_right (not_le.mp z).le,max_eq_right (ha.trans (not_le.mp z).le)]
    exact c.trans (mul_le_mul_of_nonneg_right
      (tailMono nf hf (max_le_max ha le_rfl)) (n _))
end
end Tangent
#print axioms Tangent.leftFalls
#print axioms Tangent.rightFalls
