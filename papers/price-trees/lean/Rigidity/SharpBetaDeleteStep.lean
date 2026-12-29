import Rigidity.SharpBetaInputs
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

/-- A supporting vector for the surplus vanishes off the active set,
and can be positive only at maximal elements. -/
structure SharpSupport (L : SplitRows k) (A : SplitSet k) (p g : Prices k) : Prop where
  off : ∀ i ∉ A, g i = 0
  active : 1 ≤ priceEval p g
  upper : ∀ q, priceEval q g ≤ lowerSurplus L A q
  maximal : ∀ i, 0 < g i → ∀ j ∈ A, ¬ splitAncestor L i j

theorem sharpSupport_exists (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (hs : sharpSuper L p) (ha : lowerIdeal L A) (hne : A.Nonempty) :
    ∃ g, SharpSupport L A p g := by
  obtain ⟨σ,hσ⟩ := hp.sorted
  obtain ⟨μ,hμ,_,heq,hl⟩ := lowerOrderMax_proof hk hc hp ha hσ
  refine ⟨lowerGradient L σ μ A, fun i hi => by simp [lowerGradient,hi],?_,
    fun q => lowerGradient_le hμ,?_⟩
  · rw [lowerGradient_value,←heq]
    exact hs A ha hne
  intro i hi j hj e
  have h := internal_score e hj (ha _ _ e hj) hμ (hp.ord hσ) (hl A Subset.rfl ha)
  simp only [lowerGradient,ha _ _ e hj,↓reduceIte] at hi
  linarith [log_three_lt_d9,log_two_lt_d9]

theorem SharpSupport.drop (h : SharpSupport L A p g)
    (hp : lowerCone L p) (ha : lowerIdeal L A)
    (hb : 0 ≤ b) (ho : ∀ i ∉ A, b i = 0) :
    ∃ v ∈ A, lowerIdeal L (A.erase v) ∧ ∃ t : ℝ, 0 ≤ t ∧
      0 ≤ b - t • g ∧ ∀ i ∉ A.erase v, (b - t • g) i = 0 := by
  let S := univ.filter (fun i => 0 < g i)
  have hx : S.Nonempty := by
    by_contra hh
    have he : priceEval p g ≤ 0 := by
      refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 i).le
        (le_of_not_gt (fun hi => hh ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
    linarith [h.active]
  obtain ⟨v,hv,hm⟩ := S.exists_min_image (fun i => b i/g i) hx
  have hv' := (mem_filter.mp hv).2
  have hw : v ∈ A := by by_contra he; exact hv'.ne (h.off v he).symm
  let t := b v / g v
  have ht : 0 ≤ t := div_nonneg (hb v) hv'.le
  refine ⟨v,hw,?_,t,ht,?_,?_⟩
  · intro i j e hj
    have hj' := mem_of_mem_erase hj
    refine mem_erase.mpr ⟨?_,ha _ _ e hj'⟩
    rintro rfl
    exact h.maximal _ hv' _ hj' e
  · intro i
    change 0 ≤ b i - t * g i
    rw [sub_nonneg]
    rcases le_or_gt (g i) 0 with hi|hi
    · exact (mul_nonpos_of_nonneg_of_nonpos ht hi).trans (hb i)
    exact (le_div_iff₀ hi).mp (hm i (mem_filter.mpr ⟨mem_univ _,hi⟩))
  intro i hi
  change b i - t*g i = 0
  by_cases he : i = v
  · subst i
    rw [show t = b v/g v from rfl,div_mul_cancel₀ _ hv'.ne',sub_self]
  have hi' : i ∉ A := fun e => hi (mem_erase.mpr ⟨he,e⟩)
  rw [ho _ hi',h.off _ hi',mul_zero,sub_zero]

end
end Rigidity
