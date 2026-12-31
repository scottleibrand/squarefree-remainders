import TripleDeviations
namespace TripleCount
open MeasureTheory Finset Real
noncomputable section

variable {m r k : ℕ}
abbrev Split (r k m : ℕ) := (Fin r ⊕ Fin k) ≃ Fin m
def splitAt (e : Split r k m) : Times m ≃ᵐ Times r × Times k :=
  (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl ℝ)).trans
    (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)

lemma splitPreserve (e : Split r k m) : MeasurePreserving (splitAt e) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin r ⊕ Fin k => ℝ)).comp
    (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id _))

lemma splitTotal (e : Split r k m) (x : Times m) :
    totalGap x = totalGap (splitAt e x).1 + totalGap (splitAt e x).2 := by
  rw [totalGap,←e.sum_comp x,Fintype.sum_sum_type];rfl

lemma splitWeight (e : Split r k m) (v : ℝ) (x : Times m) :
    iidWeight v x = iidWeight v (splitAt e x).1 * iidWeight v (splitAt e x).2 := by
  rw [iidWeight,←e.prod_comp (fun i => v*exp (-(v*x i))),Fintype.prod_sum_type];rfl

lemma splitSign (e : Split r k m) (x : Times m) :
    (∀ i, 0 ≤ x i) ↔ (∀ i, 0 ≤ (splitAt e x).1 i) ∧ (∀ i, 0 ≤ (splitAt e x).2 i) := by
  refine ⟨fun h => ⟨fun i => h (e (.inl i)), fun i => h (e (.inr i))⟩,?_⟩
  intro h i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl a => exact h.1 a
  | inr b => exact h.2 b

theorem splitIntegral (e : Split r k m) (v : ℝ)
    {B : Set (Times r × Times k)} (hb : MeasurableSet B) :
    (∫ x in splitAt e ⁻¹' B, iidWeight v x) =
      ∫ y in B, iidWeight v y.1 * iidWeight v y.2 := by
  have mp := splitPreserve e
  rw [←integral_indicator (hb.preimage mp.measurable),←integral_indicator hb,←mp.integral_comp']
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases h : splitAt e x ∈ B
  · rw [Set.indicator_of_mem (Set.mem_preimage.mpr h),Set.indicator_of_mem h]
    exact splitWeight e v x
  · rw [Set.indicator_of_notMem (show x ∉ splitAt e ⁻¹' B from h),Set.indicator_of_notMem h]

def finishSet (m : ℕ) (t : ℝ) := shell m (Set.Icc (t-1) t)
def firstEvent (e : Split r k m) (A : Set (Times r)) :=
  {x : Times m | (∀ i, 0 ≤ x i) ∧ (splitAt e x).1 ∈ A}

theorem firstCost (e : Split r k m) {v : ℝ} (hv : 0 < v) {A : Set (Times r)}
    (ha : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i) :
    (∫ x in firstEvent e A, iidWeight v x) = ∫ x in A, iidWeight v x := by
  have mc : MeasurableSet (cone k) := MeasurableSet.univ_pi (fun _ => measurableSet_Ici)
  have s : firstEvent e A = splitAt e ⁻¹' (A ×ˢ cone k) := by
    ext x
    rw [firstEvent,Set.mem_ofPred_eq,splitSign]
    exact ⟨fun h => ⟨h.2,fun i _ => h.1.2 i⟩,fun h =>
      ⟨⟨pos _ h.1,fun i => h.2 i (Set.mem_univ _)⟩,h.1⟩⟩
  rw [s,splitIntegral e v (ha.prod mc)]
  refine (setIntegral_prod_mul (μ:=MeasureTheory.volume) (ν:=MeasureTheory.volume)
    (iidWeight v) (iidWeight v) A (cone k)).trans ?_
  rw [normalize hv,mul_one]

theorem firstFinish (e : Split r (k+1) m) {A : Set (Times r)} (v t : ℝ)
    (ha : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i) :
    (∫ x in firstEvent e A ∩ finishSet m t, iidWeight v x) = together A k v t := by
  have s : firstEvent e A ∩ finishSet m t = splitAt e ⁻¹' simultaneous A k t := by
    ext x
    change (((∀ i, 0 ≤ x i) ∧ (splitAt e x).1 ∈ A) ∧ (∀ i, 0 ≤ x i) ∧
      t-1 ≤ totalGap x ∧ totalGap x ≤ t) ↔ ((splitAt e x).1 ∈ A ∧
      (∀ i, 0 ≤ (splitAt e x).2 i) ∧ t-totalGap (splitAt e x).1-1 ≤ totalGap (splitAt e x).2 ∧
        totalGap (splitAt e x).2 ≤ t-totalGap (splitAt e x).1)
    rw [splitTotal e,splitSign e]
    constructor
    · rintro ⟨⟨⟨_,b⟩,c⟩,_,d,f⟩
      exact ⟨c,b,by linarith,by linarith⟩
    · rintro ⟨a,b,c,d⟩
      exact ⟨⟨⟨pos _ a,b⟩,a⟩,⟨pos _ a,b⟩,by linarith,by linarith⟩
  rw [s]
  exact splitIntegral e v (simMeas ha)
end
end TripleCount
#print axioms TripleCount.firstCost
#print axioms TripleCount.firstFinish
