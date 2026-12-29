import Rigidity.WholeData
namespace Rigidity
open Finset Module Submodule
open scoped Classical
noncomputable section

variable {k d n : ℕ}

def finiteRead (L : SplitRows k) : (Fin k → ℚ) →ₗ[ℚ] (Fin (k-1) → ℚ) where
  toFun x i := x (L.right i) - x (L.left i)
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp [mul_sub]

theorem read_onto (L : SplitRows k) : Function.Surjective (finiteRead L) := by
  intro y
  refine ⟨∑ i, y i • rowIndicator L i,?_⟩
  ext j
  change (_ : Fin k → ℚ) (L.right j) - _ = _
  rw [← rowMap_apply,map_sum,Finset.sum_apply]
  simp [map_smul,Pi.smul_apply,rowMap_indicator]

def firstAxes (d n : ℕ) : Submodule ℚ (Fin d → ℚ) where
  carrier := {x | ∀ i : Fin d, n ≤ i.val → x i = 0}
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  zero_mem' := by intro i hi; simp
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

theorem firstAxes_rank (hn : n ≤ d) : finrank ℚ (firstAxes d n) = n := by
  let f : ↥(firstAxes d n) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x i => x.val (Fin.castLE hn i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases h' : i.val < n
    · exact congrFun h ⟨i.val,h'⟩
    exact (x.property i (le_of_not_gt h')).trans (y.property i (le_of_not_gt h')).symm
  have hs : Function.Surjective f := by
    intro y
    refine ⟨⟨fun i => if h : i.val < n then y ⟨i.val,h⟩ else 0,?_⟩,?_⟩
    · intro i hi
      simp [hi.not_gt]
    · funext i
      simp [f,i.isLt]
  simpa using (LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq

theorem rowSpace_read (L : SplitRows k) (n : ℕ) :
    rowSpace L n = (firstAxes (k-1) n).comap (finiteRead L) := by
  ext x
  constructor
  · intro hx i hi
    exact sub_eq_zero.mpr (hx i hi).symm
  · intro hx i hi
    exact (sub_eq_zero.mp (show x (L.right i) - x (L.left i) = 0 from hx i hi)).symm

theorem read_rank (L : SplitRows k) (U : Submodule ℚ (Fin (k-1) → ℚ)) :
    finrank ℚ (U.comap (finiteRead L)) = finrank ℚ U + finrank ℚ (finiteRead L).ker := by
  let V := U.comap (finiteRead L)
  have hk : (finiteRead L).ker ≤ V :=
    fun x hx => show finiteRead L x ∈ U from (LinearMap.mem_ker.mp hx).symm ▸ U.zero_mem
  have hh := LinearMap.finrank_range_add_finrank_ker ((finiteRead L).comp V.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq V, Submodule.map_comap_subtype, inf_eq_right.mpr hk,
    show V.map (finiteRead L) = U from map_comap_eq_of_surjective (read_onto L) _] at hh
  exact hh.symm

theorem pivot_basis {I : Type} (s : Finset I) (c : I → ℕ) (v : I → Fin d → ℚ) :
    ∃ J : Finset I, J ⊆ s ∧ LinearIndepOn ℚ v (J : Set I) ∧
      ∀ x ∈ s, v x ∈ span ℚ (v '' {y | y ∈ J ∧ c x ≤ c y}) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|h
    · subst s
      exact ⟨∅,Subset.rfl,by simp,by simp⟩
    obtain ⟨x,hx,hmin⟩ := exists_min_image s c h
    obtain ⟨J,hJ,hi,hv⟩ := ih _ (erase_ssubset hx)
    have sub := hJ.trans (erase_subset _ _)
    by_cases e : v x ∈ span ℚ (v '' (J : Set I))
    · refine ⟨J,sub,hi,fun y hy => ?_⟩
      by_cases he : y = x
      · subst y
        exact span_mono (Set.image_mono (show (J : Set I) ⊆ {z | z ∈ J ∧ c x ≤ c z} from
          fun z hz => ⟨hz,hmin _ (sub hz)⟩)) e
      exact hv y (mem_erase.mpr ⟨he,hy⟩)
    · refine ⟨insert x J,insert_subset hx sub,by rw [coe_insert]; exact hi.insert e,fun y hy => ?_⟩
      by_cases he : y = x
      · subst y
        exact subset_span ⟨x,⟨mem_insert_self _ _,le_rfl⟩,rfl⟩
      exact span_mono (Set.image_mono (show {z | z ∈ J ∧ c y ≤ c z} ⊆
        {z | z ∈ insert x J ∧ c y ≤ c z} from fun z hz => ⟨mem_insert_of_mem hz.1,hz.2⟩))
        (hv y (mem_erase.mpr ⟨he,hy⟩))
end
end Rigidity
