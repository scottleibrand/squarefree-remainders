import StationaryLimit
import TiesThin

/-! All prices in the sampled tree are different simultaneously.
In particular even the set of prices, ignoring all ancestry, has
a law without atoms. -/
namespace Ties.Link
open MeasureTheory Filter Finset Real Rigidity
open scoped Topology Classical
noncomputable section

def tieSet (D : ℕ) : Set PriceSpace := {x | Tied (priceAt x.val) D []}

theorem tie_measurable (D : ℕ) : MeasurableSet (tieSet D) := by
  unfold tieSet Tied
  simp only [Set.ofPred_exists,List.nil_append]
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.iUnion
  intro v
  by_cases a : u.length ≤ D ∧ v.length ≤ D ∧ u ≠ v
  · have z : {x : PriceSpace | u.length ≤ D ∧ v.length ≤ D ∧ u ≠ v ∧
        priceAt x.val u = priceAt x.val v} =
        {x : PriceSpace | priceAt x.val u = priceAt x.val v} :=
      Set.ext (fun _ => ⟨fun k => k.2.2.2,fun k => ⟨a.1,a.2.1,a.2.2,k⟩⟩)
    rw [z]
    exact measurableSet_eq_fun ((priceAt_cont u).comp continuous_subtype_val).measurable
      ((priceAt_cont v).comp continuous_subtype_val).measurable
  push Not at a
  have z : {x : PriceSpace | u.length ≤ D ∧ v.length ≤ D ∧ u ≠ v ∧
      priceAt x.val u = priceAt x.val v} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun _ e => e.2.2.1 (a e.1 e.2.1))
  rw [z]
  exact MeasurableSet.empty

theorem tie_view (x : PriceSpace) (w : Word) (D) :
    view w x ∈ tieSet D ↔ Tied (priceAt x.val) D w := by
  simp only [tieSet,Set.mem_ofPred_eq,Tied,List.nil_append,view,priceAt_append,
    mul_right_inj' (priceAt_pos x.val w).ne']

theorem travel_share (x : PriceSpace) (D n) :
    travel (flag (tieSet D)) n x = share (flow x) (Tied (priceAt x.val) D) n := by
  unfold travel share
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  simp only [flag,Set.indicator_apply,tie_view,mul_ite,mul_one,mul_zero]

theorem root_no_ties (P : Law) (h : P.ratio priceRatio = blockExponent) (D) :
    ∀ᵐ x ∂P.ν, x ∉ tieSet D := by
  apply null_from_levels P h (tie_measurable D)
  filter_upwards [maximizer_current P h] with x c
  simp only [travel_share]
  exact ties_thin (of_box _) ((agree _).mp x.property) c
    (by positivity) benchmarkPacking.chains D

theorem distinct_prices (P : Law) (h : P.ratio priceRatio = blockExponent) :
    ∀ᵐ x ∂P.ν, Function.Injective (priceAt x.val) := by
  have t : ∀ᵐ x ∂P.ν, ∀ D, x ∉ tieSet D := ae_all_iff.mpr (root_no_ties P h)
  filter_upwards [t] with x e u v z
  by_contra ne
  exact e (max u.length v.length)
    ⟨u,v,le_max_left _ _,le_max_right _ _,ne,by simpa using z⟩

theorem diffuse_spectrum (P : Law) (h : P.ratio priceRatio = blockExponent)
    (A : Set PriceSpace) (a : A.Countable) :
    ∀ᵐ x ∂P.ν, ∀ y ∈ A, spectrum x ≠ spectrum y :=
  avoids_countable P h (distinct_prices P h) A a

theorem diffuse_quotient (P : Law) (h : P.ratio priceRatio = blockExponent)
    (A : Set PriceSpace) (a : A.Countable) :
    ∀ᵐ x ∂P.ν, ∀ y ∈ A, ¬unordered x y := by
  filter_upwards [diffuse_spectrum P h A a] with x v y m u
  exact v _ m u.spectrum_eq

theorem strong_answer :
    ∃ z : ℝ, limitingExponent z ∧ IsLUB finiteExponents z ∧ z ∉ finiteExponents ∧
      IsGreatest (Set.range fun P : Law => P.ratio priceRatio) (z/(1-z)) ∧
      ∀ P : Law, P.ratio priceRatio = z/(1-z) →
        (∀ᵐ x ∂P.ν, Function.Injective (priceAt x.val)) ∧
        ∀ A : Set PriceSpace, A.Countable →
          ∀ᵐ x ∂P.ν, ∀ y ∈ A, spectrum x ≠ spectrum y ∧ ¬unordered x y := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  refine ⟨z,hz,(sharp hz).1,(sharp hz).2,?_⟩
  rw [←exponent hz]
  refine ⟨law_exists,fun P h => ⟨distinct_prices P h,fun A a => ?_⟩⟩
  filter_upwards [diffuse_spectrum P h A a] with x v y m
  exact ⟨v y m,fun u => v y m u.spectrum_eq⟩

#print axioms Ties.Link.tie_measurable
#print axioms Ties.Link.travel_share
#print axioms Ties.Link.root_no_ties
#print axioms Ties.Link.distinct_prices
#print axioms Ties.Link.diffuse_spectrum
#print axioms Ties.Link.diffuse_quotient
#print axioms Ties.Link.strong_answer
end
end Ties.Link
