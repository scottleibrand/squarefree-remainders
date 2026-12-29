import Rigidity.QuotientChain
import Rigidity.PressLayers
import Rigidity.EntropyTopology

/-! Reuse each weak subflag test after projecting the rows. The pullback
is intersected with the original stage, so the codimension is unchanged. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}


def restrictLinear (f : Fin k → Fin n) : (Fin n → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun x := x ∘ f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictSpace (f : Fin k → Fin n) (F : EntropyFlag n r) (i : Fin (r+1)) :=
  (F.V i).map (restrictLinear f)

def restrictLaw (f : Fin k → Fin n) (F : EntropyFlag n r) (i : Fin (r+1)) :=
  finitePush (fun x : BitColumn n => x ∘ f) (F.law i)

variable (f : Fin k → Fin n) (F : EntropyFlag n r) (i : Fin (r+1))

theorem restrictSpace_mono : Monotone (restrictSpace f F) :=
  fun _ _ h => Submodule.map_mono (F.growing.monotone h)

theorem restrictSpace_diagonal : diagonalLine k ≤ restrictSpace f F i := by
  have eq : (diagonalLine n).map (restrictLinear f) = diagonalLine k := by
    rw [diagonalLine,Submodule.map_span,Set.image_singleton]
    rfl
  exact eq.symm.le.trans (Submodule.map_mono (F.aboveDiagonal i).le)

theorem restrictSpace_generated :
    Submodule.span ℚ (Set.range (@liftBits k) ∩
      (restrictSpace f F i : Set (Fin k → ℚ))) = restrictSpace f F i := by
  apply le_antisymm (Submodule.span_le.mpr fun _ h => h.2)
  conv_lhs => unfold restrictSpace; rw [←F.generated i,Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨⟨b,rfl⟩,hb⟩,rfl⟩
  exact ⟨⟨b ∘ f,rfl⟩,Submodule.mem_map_of_mem hb⟩

private theorem restrict_total_aux {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y) (p : X → ℝ) :
    (∑ y, finitePush g p y) = ∑ x, p x := sum_fiberwise univ g p

private theorem restrict_support_aux {X Y : Type} [Fintype X] (g : X → Y) (p : X → ℝ)
    (y : Y) (h : ∀ x, g x = y → p x = 0) : finitePush g p y = 0 :=
  sum_eq_zero fun x hx => h x (mem_filter.mp hx).2

theorem restrictLaw_total : ∑ y, restrictLaw f F i y = 1 := by
  rw [restrictLaw,restrict_total_aux,F.total]

theorem restrictLaw_nonneg (x) : 0 ≤ restrictLaw f F i x :=
  sum_nonneg fun y _ => F.nonneg i y

theorem restrictLaw_supported (x) (hx : liftBits x ∉ restrictSpace f F i) :
    restrictLaw f F i x = 0 := by
  unfold restrictLaw
  refine restrict_support_aux _ _ _ fun y eq => F.supported i y fun e => hx ?_
  rw [←eq]
  exact Submodule.mem_map_of_mem e

private theorem restrict_rank_aux (V : RowSpace n) :
    finrank ℚ (V.map (restrictLinear f)) + finrank ℚ (V ⊓ (restrictLinear f).ker : RowSpace n) =
    finrank ℚ V := by
  have h := LinearMap.finrank_range_add_finrank_ker ((restrictLinear f).comp V.subtype)
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq V,Submodule.map_comap_subtype] at h
  exact h

private theorem restrict_rank (U : RowSpace k) (h : U ≤ restrictSpace f F i) :
    finrank ℚ (F.V i) - finrank ℚ (F.V i ⊓ U.comap (restrictLinear f) : RowSpace n) =
    finrank ℚ (restrictSpace f F i) - finrank ℚ U := by
  let g := restrictLinear f
  have hm : (F.V i ⊓ U.comap g : RowSpace n).map g = U := by
    apply le_antisymm (Submodule.map_le_iff_le_comap.mpr inf_le_right)
    intro v hv
    obtain ⟨x,hx,rfl⟩ := h hv
    exact ⟨x,⟨hx,hv⟩,rfl⟩
  have hl : g.ker ≤ U.comap g := by
    intro x hx
    simp [Submodule.mem_comap,LinearMap.mem_ker.mp hx]
  rw [← restrict_rank_aux f (F.V i),
      ← restrict_rank_aux f (F.V i ⊓ U.comap g : RowSpace n),hm,inf_assoc,
      inf_eq_right.mpr hl,Nat.add_sub_add_right]
  rfl

private theorem restrict_entropy (U : RowSpace k) :
    pressEntropy (F.law i) (F.V i ⊓ U.comap (restrictLinear f)) =
    pressEntropy (restrictLaw f F i) U := by
  unfold pressEntropy restrictLaw
  rw [partitionEntropy_push]
  unfold partitionEntropy
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : liftBits x ∈ F.V i
  · congr 2
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : liftBits y ∈ F.V i
    · simp only [Submodule.mem_inf,Submodule.sub_mem _ hx hy,true_and,
        Submodule.mem_comap,map_sub]
      rfl
    simp [F.supported i y hy]
  simp [F.supported i x hx]

theorem restrict_tests (hw : weakEntropy F) (U : Fin (r+1) → RowSpace k)
    (hm : Monotone U) (hu : ∀ i, diagonalLine k ≤ U i ∧ U i ≤ restrictSpace f F i) :
    0 ≤ ∑ i, stageLength F 0 i * (pressEntropy (restrictLaw f F i) (U i) -
        pressRank (restrictSpace f F i) (U i)) := by
  let W := fun i => F.V i ⊓ (U i).comap (restrictLinear f)
  have hW : subflagTest F W := by
    refine ⟨fun i j e => inf_le_inf (F.growing.monotone e) (Submodule.comap_mono (hm e)),
      fun j => ⟨le_inf (F.aboveDiagonal j).le ?_,inf_le_left⟩⟩
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    exact (hu j).1 (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
  apply (hw W hW).trans_eq
  refine sum_congr rfl fun j _ => ?_
  have hr : rankCost F W j = pressRank (restrictSpace f F j) (U j) := by
    unfold rankCost W
    rw [restrict_rank f F j (U j) (hu j).2]
    exact Nat.cast_sub (Submodule.finrank_mono (hu j).2)
  rw [hr]
  exact congrArg (fun t => stageLength F 0 j * (t - _)) (restrict_entropy f F j (U j))

end
end Rigidity
