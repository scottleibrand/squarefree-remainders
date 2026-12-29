import Rigidity.GradeProof
import Rigidity.PivotBasis
import Rigidity.RowClock

/-! One chronology realises all the active sets, even if several slots
are introduced simultaneously. The linear map to split differences
remains in the original labels. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k r : ℕ} (G : GradeData k r)

def gradeRows (i : Fin (r+1)) : RowSpace k := (axesOf (G.A i)).comap (finiteRead G.L)

private theorem activation_order (he : G.A (Fin.last r) = univ) :
    ∃ e : Equiv.Perm (Slot k), ∀ i, ∀ v w : Slot k, v < w → e w ∈ G.A i → e v ∈ G.A i := by
  let s (v) := univ.filter (fun i => v ∈ G.A i)
  have hs (v) : (s v).Nonempty := ⟨Fin.last r,mem_filter.mpr ⟨mem_univ _,by simp [he]⟩⟩
  let t (v) := (s v).min' (hs v)
  have ht (i v) : t v ≤ i ↔ v ∈ G.A i :=
    ⟨fun h => G.grows h (mem_filter.mp (min'_mem _ (hs v))).2,
      fun h => min'_le _ i (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  let key (v) := toLex (t v,v)
  have hinj : Function.Injective key := fun _ _ h => congrArg (fun x => (ofLex x).2) h
  let S := univ.image key
  have hc : #S = k-1 := by simp [S,card_image_of_injective _ hinj,Slot]
  have aux (i : Slot k) : ∃ v, key v = S.orderEmbOfFin hc i := by
    obtain ⟨v,_,hv⟩ := mem_image.mp (S.orderEmbOfFin_mem hc i)
    exact ⟨v,hv⟩
  choose a ha using aux
  have hi : Function.Injective a := by
    intro i j h
    apply (S.orderEmbOfFin hc).injective
    rw [← ha,← ha,h]
  refine ⟨Equiv.ofBijective a (Finite.injective_iff_bijective.mp hi),?_⟩
  intro i v w hvw hw
  have h := (S.orderEmbOfFin hc).strictMono hvw
  rw [←ha,←ha] at h
  simp only [key,Prod.Lex.toLex_lt_toLex] at h
  exact (ht _ (a v)).mp ((show t (a v) ≤ t (a w) from h.elim le_of_lt
    (fun h => h.1.le)).trans ((ht _ (a w)).mpr hw))

theorem gradeRows_prefix (he : G.A (Fin.last r) = univ) :
    ∃ M : SplitRows k, prefixRows M (gradeRows G) := by
  obtain ⟨e,h⟩ := activation_order G he
  let S i := univ.filter fun v => e v ∈ G.A i
  have hs (i v) : v ∈ S i ↔ e v ∈ G.A i := by simp [S]
  have ht (i v) : v ∈ S i ↔ v.val < #(S i) := by
    constructor
    · intro hv
      rw [← Fin.card_Iio v]
      exact card_lt_card ⟨fun w hw => (hs _ _).mpr (h i w v (mem_Iio.mp hw) ((hs _ _).mp hv)),
        fun he => (lt_irrefl v) (mem_Iio.mp (he hv))⟩
    intro hv
    by_contra hn
    have hl : S i ⊆ Iio v := by
      intro w hw
      rw [mem_Iio]
      rcases lt_trichotomy w v with hl|hl|hl
      · exact hl
      · exact (hn (hl ▸ hw)).elim
      exact (hn ((hs _ _).mpr (h i v w hl ((hs _ _).mp hw)))).elim
    rw [← Fin.card_Iio v] at hv
    exact hv.not_ge (card_le_card hl)
  refine ⟨permuteRows G.L e,fun i => #(S i),fun i x => ⟨?_,?_⟩⟩
  · intro hx v hv
    exact (sub_eq_zero.mp (hx (e v) fun h' => hv.not_gt ((ht _ _).mp ((hs _ _).mpr h')))).symm
  intro hx v hv
  obtain ⟨u,rfl⟩ := e.surjective v
  exact sub_eq_zero.mpr (hx u (le_of_not_gt fun h' => hv ((hs _ _).mp ((ht _ _).mpr h')))).symm

theorem gradeRows_top (he : G.A (Fin.last r) = univ) :
    gradeRows G (Fin.last r) = ⊤ := by
  refine eq_top_iff.mpr fun x _ v hv => ?_
  exact (hv (by simp [he])).elim

theorem finiteRead_ker (L : SplitRows k) : (finiteRead L).ker = diagonalLine k := by
  rw [← rowSpace_zero L]
  ext x
  rw [LinearMap.mem_ker]
  exact ⟨fun h i _ => (sub_eq_zero.mp (congrFun h i)).symm,
    fun h => funext fun i => sub_eq_zero.mpr (h i (Nat.zero_le _)).symm⟩

theorem gradeRows_rank (i : Fin (r+1)) :
    Module.finrank ℚ (gradeRows G i) = #(G.A i) + Module.finrank ℚ (finiteRead G.L).ker :=
  (read_rank G.L (axesOf (G.A i))).trans (congrArg (· + _) (axesOf_rank _))

theorem gradeRows_diagonal (h0 : (G.A 0).Nonempty) (i : Fin (r+1)) :
    diagonalLine k < gradeRows G i := by
  rw [←finiteRead_ker G.L]
  have hh : (finiteRead G.L).ker ≤ gradeRows G i := by
    intro x hx
    rw [gradeRows,Submodule.mem_comap,LinearMap.mem_ker.mp hx]
    exact Submodule.zero_mem _
  apply lt_of_le_of_ne hh
  intro h
  have h' := congrArg (fun V : RowSpace k => Module.finrank ℚ V) h
  change Module.finrank ℚ (finiteRead G.L).ker = Module.finrank ℚ (gradeRows G i) at h'
  rw [gradeRows_rank] at h'
  have hm : 0 < #(G.A i) := card_pos.mpr (h0.mono (G.grows (Fin.zero_le i)))
  omega

theorem gradeRows_growing (hg : StrictMono G.A) : StrictMono (gradeRows G) := by
  intro i j hij
  refine lt_of_le_of_ne (Submodule.comap_mono (axesOf_mono (G.grows hij.le))) ?_
  intro h
  have h' := congrArg (fun V : RowSpace k => Module.finrank ℚ V) h
  change Module.finrank ℚ (gradeRows G i) = Module.finrank ℚ (gradeRows G j) at h'
  rw [gradeRows_rank,gradeRows_rank] at h'
  have hm : #(G.A i) < #(G.A j) := card_lt_card (hg hij)
  omega

theorem gradeRows_generated (he : G.A (Fin.last r) = univ) (i : Fin (r+1)) :
    Submodule.span ℚ (Set.range (@liftBits k) ∩ (gradeRows G i : Set (Fin k → ℚ))) =
      gradeRows G i := by
  obtain ⟨L,n,h⟩ := gradeRows_prefix G he
  rw [show gradeRows G i = rowSpace L (n i) from Submodule.ext (h i)]
  exact rowSpace_generated _ _

end
end Rigidity
