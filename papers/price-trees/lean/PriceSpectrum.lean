import ReturnPath

/-! A positive atom even in the set of prices, forgetting how they
are arranged, would give two returns through different branches.
The corresponding two products agree by commutativity. -/
namespace Ties.Link
open MeasureTheory Filter Real Finset Rigidity
open scoped Classical
noncomputable section
variable {x y : PriceSpace}

def spectrum (x : PriceSpace) : Set ℝ := Set.range (priceAt x.val)

theorem spectrum_measurable (y : PriceSpace) :
    MeasurableSet {x | spectrum x = spectrum y} := by
  have eq : {x | spectrum x = spectrum y} =
      ({x : PriceSpace | ∀ w, ∃ v, priceAt x.val w = priceAt y.val v} ∩
       {x : PriceSpace | ∀ v, ∃ w, priceAt x.val w = priceAt y.val v}) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff]
    constructor
    · intro h
      constructor
      · intro w
        have a : priceAt x.val w ∈ spectrum y := h ▸ (show priceAt x.val w ∈ spectrum x from
          ⟨w,rfl⟩)
        obtain ⟨v,e⟩ := a
        exact ⟨v,e.symm⟩
      intro v
      have a : priceAt y.val v ∈ spectrum x := by rw [h];exact ⟨v,rfl⟩
      exact a
    rintro ⟨u,v⟩
    apply Set.Subset.antisymm
    · rintro _ ⟨w,rfl⟩
      obtain ⟨j,q⟩ := u w
      exact ⟨j,q.symm⟩
    rintro _ ⟨w,rfl⟩
    exact v w
  rw [eq]
  simp only [Set.ofPred_forall,Set.ofPred_exists]
  exact MeasurableSet.inter
    (MeasurableSet.iInter (fun i => MeasurableSet.iUnion (fun _ =>
      measurableSet_eq_fun ((priceAt_cont i).comp continuous_subtype_val).measurable
        measurable_const)))
    (MeasurableSet.iInter (fun _ => MeasurableSet.iUnion (fun i =>
      measurableSet_eq_fun ((priceAt_cont i).comp continuous_subtype_val).measurable
        measurable_const)))

theorem unordered.spectrum_eq (h : unordered x y) : spectrum x = spectrum y := by
  obtain ⟨e,_,_,u⟩ := h
  apply Set.Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    exact ⟨_,(u w).symm⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨w,rfl⟩ := e.surjective v
  exact ⟨_,u w⟩

theorem product_collision (a b : Word)
    (h : spectrum (view (false::a) x) = spectrum x)
    (k : spectrum (view (true::b) x) = spectrum x) :
    ¬Function.Injective (priceAt x.val) := by
  have v : priceAt x.val (true::b) ∈ spectrum (view (false::a) x) := by
    rw [h]; exact ⟨_,rfl⟩
  have w : priceAt x.val (false::a) ∈ spectrum (view (true::b) x) := by
    rw [k]; exact ⟨_,rfl⟩
  obtain ⟨u,m⟩ := v
  obtain ⟨t,n⟩ := w
  intro inj
  apply (show (false::a)++u ≠ (true::b)++t by simp)
  apply inj
  change priceAt (priceShift (false::a) x.val) u = _ at m
  change priceAt (priceShift (true::b) x.val) t = _ at n
  rw [priceAt_append,priceAt_append,m,n,mul_comm]

theorem diffuse_of_injective (P : Law) (h : P.ratio priceRatio = blockExponent)
    (u : ∀ᵐ x ∂P.ν, Function.Injective (priceAt x.val)) (y : PriceSpace) :
    ∀ᵐ x ∂P.ν, spectrum x ≠ spectrum y := by
  filter_upwards [returns P h (spectrum_measurable y),u] with x t f e
  obtain ⟨a,m⟩ := t e false
  obtain ⟨b,n⟩ := t e true
  exact product_collision a b ((show _ = spectrum y from m).trans e.symm)
    ((show _ = spectrum y from n).trans e.symm) f

#print axioms Ties.Link.spectrum_measurable
#print axioms Ties.Link.product_collision
#print axioms Ties.Link.diffuse_of_injective
end
end Ties.Link
