import StationaryFlow

/-! Finite quotient support, allowing all possible independent swaps.
The stronger intermediate conclusion excludes even a finite menu
of ratios for just the two root edges in the stationary distribution. -/
namespace Ties.Link
open Finset Real Rigidity MeasureTheory Filter
open scoped Classical
noncomputable section

def unordered (x y : PriceSpace) :=
  ∃ e : Equiv.Perm Word, e [] = [] ∧
    (∀ w, ∃ flip : Bool, ∀ i : Bool, e (w++[i]) = e w ++ [i ^^ flip]) ∧
    ∀ w, priceAt x.val w = priceAt y.val (e w)

def finiteSupport (P : Law) := ∃ A : Finset PriceSpace,
  ∀ᵐ x ∂P.ν, ∃ y ∈ A, unordered x y

lemma unordered.entry {x y : PriceSpace} (u : unordered x y) (i : Bool) :
    ∃ j, priceRatio i x = priceRatio j y := by
  obtain ⟨e,z,r,h⟩ := u
  obtain ⟨f,k⟩ := r []
  refine ⟨i ^^ f,?_⟩
  have a := h ([]++[i])
  rw [k,z,priceAt_child,priceAt_child,priceAt,priceAt,one_mul,one_mul] at a
  exact a

lemma tree_rates {x : PriceSpace} {A : Finset ℝ}
    (h : ∀ w i, priceRatio i (view w x) ∈ A) : finiteRates (priceAt x.val) := by
  let f := Fintype.equivFin ↥A
  refine ⟨_,fun a => (f.symm a).val,fun w i => f ⟨_,h w i⟩,?_⟩
  intro w i
  dsimp only
  rw [priceAt_child,Equiv.symm_apply_apply]
  change _ = priceAt x.val w * (x.val (w++[]) i : ℝ)
  rw [List.append_nil]

theorem no_finite_menu (P : Law) (g : P.ratio priceRatio = blockExponent)
    (A : Finset ℝ) : ¬∀ᵐ x ∂P.ν, ∀ i, priceRatio i x ∈ A := by
  intro h
  obtain ⟨_,e,f⟩ := ((everywhere_ae P g h).and (infinite_rates_ae P g)).exists
  exact f (tree_rates e)

theorem no_finite_support (P : Law) (g : P.ratio priceRatio = blockExponent) :
    ¬finiteSupport P := by
  rintro ⟨A,h⟩
  apply no_finite_menu P g (A.biUnion (fun y => univ.image (fun b => priceRatio b y)))
  filter_upwards [h] with x v i
  obtain ⟨y,b,u⟩ := v
  obtain ⟨j,m⟩ := u.entry i
  exact mem_biUnion.mpr ⟨y,b,mem_image.mpr ⟨j,mem_univ _,m.symm⟩⟩

/-- The exponent is attained by stationary laws. Every attaining
law has infinite support modulo arbitrary changes of orientation. -/
theorem support_answer :
    ∃ z : ℝ, limitingExponent z ∧
      IsGreatest (Set.range fun P : Law => P.ratio priceRatio) (z/(1-z)) ∧
      (∀ P : Law, P.ratio priceRatio = z/(1-z) → ¬finiteSupport P) ∧
      IsLUB finiteExponents z ∧ z ∉ finiteExponents := by
  obtain ⟨z,hz,_⟩ := rate_theorem
  refine ⟨z,hz,?_,?_,sharp hz⟩
  · rw [←exponent hz]; exact law_exists
  rw [←exponent hz]
  exact no_finite_support

#print axioms Ties.Link.no_finite_menu
#print axioms Ties.Link.no_finite_support
#print axioms Ties.Link.support_answer
end
end Ties.Link
