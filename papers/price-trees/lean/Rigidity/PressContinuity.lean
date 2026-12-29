import Rigidity.PressBound

/-! The total weight of cut positions having a given mask is continuous,
even though their order need not be continuous. Möbius inversion gives
a short proof without a genericity assumption on the prices. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

variable {p : Prices k}

def PressCuts.atMask (C : PressCuts p) (S : Finset (Slot k)) :=
  ∑ i, if C.mask i = S then C.w i else 0

theorem pressMask_cover (C : PressCuts p) (S : Finset (Slot k)) (hS : S.Nonempty) :
    ∑ i, (if S ⊆ C.mask i then C.w i else 0) = S.inf' hS p := by
  obtain ⟨j,hj,hm⟩ := exists_min_image _ C.order hS
  have he : S.inf' hS p = p j :=
    le_antisymm (inf'_le p hj) (le_inf' _ _ fun i hi => C.ordered _ _ (hm i hi))
  rw [he,←C.recover j]
  refine sum_congr rfl fun i _ => ?_
  have h : S ⊆ C.mask i ↔ C.order i ≤ C.order j :=
    ⟨fun e => (mem_filter.mp (e hj)).2,
      fun e u hu => mem_filter.mpr ⟨mem_univ _,e.trans (hm _ hu)⟩⟩
  simp [h]

theorem pressMask_inversion (C : PressCuts p) (S : Finset (Slot k)) (hS : S.Nonempty) :
    C.atMask S = S.inf' hS p -
      ∑ T ∈ univ.filter (fun T => S ⊂ T), C.atMask T := by
  rw [←pressMask_cover C S hS]
  unfold PressCuts.atMask
  rw [sum_comm (s := univ.filter (fun T => S ⊂ T)),←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_ite_eq,mem_filter,mem_univ,true_and]
  by_cases e : C.mask i = S
  · simp [e]
  by_cases h : S ⊆ C.mask i
  · have gt : S ⊂ C.mask i := ⟨h,fun h' => e (Subset.antisymm h' h)⟩
    simp [h,e,gt]
  have ng : ¬ S ⊂ C.mask i := fun z => h z.1
  simp [h,e,ng]

theorem pressMask_continuous (S : Finset (Slot k)) :
    ∃ f : Prices k → ℝ, Continuous f ∧ ∀ p, ∀ C : PressCuts p, f p = C.atMask S := by
  by_cases hS : S.Nonempty
  · let T := univ.filter (fun T => S ⊂ T)
    have h (s : T) : ∃ f : Prices k → ℝ, Continuous f ∧
        ∀ p, ∀ C : PressCuts p, f p = C.atMask s := pressMask_continuous s.val
    choose f hf he using h
    let g := S.inf' hS (fun i => fun p : Prices k => p i)
    have hg : Continuous g := Continuous.finset_inf' _ (fun _ _ => continuous_apply _)
    refine ⟨fun p => g p - ∑ s : T, f s p,
      hg.sub (continuous_finsetSum _ fun s _ => hf s), fun p C => ?_⟩
    rw [pressMask_inversion C _ hS]
    simp only [g,Finset.inf'_apply,fun s => he s p C]
    exact congrArg (fun r => S.inf' hS p - r) (sum_attach T C.atMask)
  have e := not_nonempty_iff_eq_empty.mp hS
  refine ⟨fun _ => 0,continuous_const,fun p C => ?_⟩
  have no (i : Slot k) : C.mask i ≠ S := by
    have hi : i ∈ C.mask i := mem_filter.mpr ⟨mem_univ _,le_rfl⟩
    exact fun h => by rw [h,e] at hi; simp at hi
  simp [PressCuts.atMask,no]
termination_by k-1-S.card
decreasing_by
  have le := card_le_univ s.val
  rw [Fintype.card_fin] at le
  have lt := card_lt_card (mem_filter.mp s.property).2
  omega


theorem pressObservable_continuous (g : Finset (Slot k) → ℝ) :
    ∃ f : Prices k → ℝ, Continuous f ∧ ∀ p, ∀ C : PressCuts p,
      f p = ∑ i, C.w i * g (C.mask i) := by
  choose a ha he using (pressMask_continuous (k := k))
  refine ⟨fun p => ∑ S, a S p * g S,
    continuous_finsetSum _ fun S _ => (ha S).mul continuous_const,fun p C => ?_⟩
  simp only [fun S => he S p C,PressCuts.atMask,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem pressStatic_of_optimizer (hk : 2 ≤ k) (ho : pressOptimizers k)
    {L : SplitRows k} {n : Fin k} {V : RowSpace k} {μ : BitColumn k → ℝ}
    (hc : canonicalRows L) (hv : V ≤ rowSpace L n.val)
    (hμ : μ ∈ probVectors (BitColumn k)) (hs : ∀ x, μ x ≠ 0 → liftBits x ∈ V)
    (hp : p ∈ conePrices L) (C : PressCuts p) :
    C.bill L V μ ≤ splitPressure L n.val p := by
  obtain ⟨f,hf,h⟩ := pressObservable_continuous (pressAccount L V μ)
  have e : C.bill L V μ = f p := (h p C).symm
  rw [e]
  refine pressExtend hk hf (splitPressure_continuous L n.val) ?_ p hp
  intro q hq hpos
  obtain ⟨D⟩ := pressCuts_exists hq.1.1
  obtain ⟨O⟩ := ho L hc n q hq hpos D
  rw [h q D]
  exact pressStatic_optimum hc hv hμ hs hq hpos O

theorem pressPoint_of_optimizer (hk : 2 ≤ k) (ho : pressOptimizers k) : pressPoint k hk := by
  intro r F P q p hp C
  exact pressStatic_of_optimizer hk ho P.inside (pressLayout_le P hk q)
    ⟨F.nonneg q,F.total q⟩ (fun x hx => by_contra fun h => hx (F.supported q x h)) hp C

end
end Rigidity
