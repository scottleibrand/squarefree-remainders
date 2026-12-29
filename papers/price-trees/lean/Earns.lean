import Prepend

/-! Exact integrals for each row of the erasure procedure. -/
namespace Ties
open Finset MeasureTheory Filter
noncomputable section

structure Earns (f : ℝ → ℝ) (c : ℝ) : Prop where
  int : Integrable f
  value : ∫ t, f t = c

variable {S V : Finset Word} {A : Word → ℝ} {t u c : ℝ}
  {f g : ℝ → ℝ}

lemma Earns.congr (h : Earns f c) (e : f =ᵐ[volume] g) : Earns g c :=
  ⟨h.int.congr e,(integral_congr_ae e.symm).trans h.value⟩

lemma Earns.scale (h : Earns f c) (a : ℝ) : Earns (fun t => a*f t) (a*c) :=
  ⟨h.int.const_mul _,by rw [integral_const_mul,h.value]⟩

lemma earns_sum {X : Type} {F : X → ℝ → ℝ} {C : X → ℝ}
    (s : Finset X) (h : ∀ x ∈ s, Earns (F x) (C x)) :
    Earns (fun t => ∑ x ∈ s, F x t) (∑ x ∈ s, C x) := by
  have i (x) (hx : x ∈ s) := (h x hx).int
  exact ⟨integrable_finsetSum _ i,by
    rw [integral_finsetSum _ i]
    exact sum_congr rfl (fun x hx => (h x hx).value)⟩

lemma earns_delay (h : Earns f c) (he : 0 ≤ u) (b : ℝ) :
    Earns (fun t => pulse 0 u b t + f (t-u)) (u*b+c) := by
  have q := measurePreserving_sub_right (volume : Measure ℝ) u
  have eq : (∫ t : ℝ, f (t-u)) = ∫ t, f t :=
    q.integral_comp (MeasurableEquiv.subRight u).measurableEmbedding f
  have i : Integrable (fun t => f (t-u)) := q.integrable_comp_of_integrable h.int
  refine ⟨(pulse_hasIntegral _ _ _).add i,?_⟩
  rw [integral_add (pulse_hasIntegral _ _ _) i,pulse_area he,sub_zero,eq,h.value]

theorem earn_step (e : S ⊆ V) (a : Times S A) (hu : 0 ≤ u)
    (F : Finset Word → ℝ) (z : F ∅ = 0)
    (h : Earns (fun t => F (active S A t)) c) :
    Earns (fun t => F (active V (advance V A u) t)) (u * F V + c) := by
  apply (earns_delay h hu (F V)).congr
  filter_upwards [ae_other 0,ae_other u] with t nz ne
  by_cases t0 : 0 < t
  · rcases lt_or_gt_of_ne ne with lt|lt
    · have p : t ∈ Set.Icc 0 u := ⟨t0.le,lt.le⟩
      rw [pulse,Set.indicator_of_mem p,active_empty S A (by linarith : t-u ≤ 0),
        z,add_zero,active_first _ a.nn t0 lt]
    · have p : t ∉ Set.Icc 0 u := fun e => lt.not_ge e.2
      rw [pulse,Set.indicator_of_notMem p,zero_add,active_rest e a hu lt]
  · have p : t ∉ Set.Icc 0 u := fun e => nz (le_antisymm (not_lt.mp t0) e.1)
    rw [pulse,Set.indicator_of_notMem p,zero_add,active_empty S A (by linarith : t-u ≤ 0),
      active_empty _ _ (not_lt.mp t0)]

lemma earns_pulse (hd : 0 ≤ u) (c : ℝ) : Earns (pulse 0 u c) (u*c) :=
  ⟨pulse_hasIntegral _ _ _,by rw [pulse_area hd,sub_zero]⟩

theorem Earns.le {x y : ℝ} (a : Earns f x) (b : Earns g y) (h : ∀ t, f t ≤ g t) :
    x ≤ y := by rw [← a.value,← b.value]; exact integral_mono a.int b.int h

theorem Earns.le_ae {x y : ℝ} (a : Earns f x) (b : Earns g y) (h : f ≤ᵐ[volume] g) :
    x ≤ y := by rw [← a.value,← b.value]; exact integral_mono_ae a.int b.int h

#print axioms earn_step
#print axioms earns_sum
end
end Ties
