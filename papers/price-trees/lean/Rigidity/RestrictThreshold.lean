import Rigidity.RestrictMerge

namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}

variable {f : Fin k → Fin n} {F : EntropyFlag n r} {x : ℝ}

theorem restrict_constant (i : Fin (r+1)) (hk : 2 ≤ k)
    (h : ∀ u v, ∀ t ∈ F.V i, t (f u) = t (f v)) :
    restrictSpace f F i = diagonalLine k := by
  refine le_antisymm ?_ (restrictSpace_diagonal f F i)
  rintro _ ⟨t,ht,rfl⟩
  let o : Fin k := ⟨0,by omega⟩
  refine Submodule.mem_span_singleton.mpr ⟨t (f o),?_⟩
  ext u
  change t (f o) * 1 = t (f u)
  rw [mul_one,h o u t ht]

theorem restrict_weak_threshold (hk : 2 ≤ k) (hf : weakEntropy F)
    {q : Fin (r+1)} (hs : separatesRows (restrictSpace f F q))
    (hx : ∀ i, x < F.time i → restrictSpace f F i = diagonalLine k) :
    F.time q ≤ x * separationThreshold k := by
  have hn : diagonalLine k < restrictSpace f F q := by
    refine lt_of_le_not_ge (restrictSpace_diagonal _ _ _) fun h => ?_
    obtain ⟨v,hv,he⟩ := hs ⟨0,by omega⟩ ⟨1,by omega⟩ (by simp)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h hv)
    exact he rfl
  obtain ⟨m,⟨S⟩⟩ := restrictSchedule_exists hn
  have hle (i) (e : diagonalLine k < restrictSpace f F i) : F.time i ≤ x :=
    le_of_not_gt fun h => e.ne' (hx i h)
  have px : 0 < x := (F.timeRange q).1.trans_le (hle q hn)
  have hp (i) : S.clock i / x ∈ Set.Ioc (0:ℝ) 1 := by
    obtain ⟨j,hj,ej⟩ := S.clock_repr i
    rw [ej]
    exact ⟨div_pos (F.timeRange j).1 px,
      (div_le_one px).mpr (hle _ ((S.strict i).trans_le hj))⟩
  let G : EntropyFlag k m := {
    V := S.A
    aboveDiagonal := S.strict
    growing := S.grows
    generated := fun i => by
      obtain ⟨j,hj⟩ := S.occurs i
      rw [←hj]; exact restrictSpace_generated f F j
    time := fun i => S.clock i / x
    timeRange := hp
    descending := fun _ _ e => (div_lt_div_iff_of_pos_right px).mpr (S.clock_descending e)
    law := S.law
    nonneg := fun i y => sum_nonneg (s := univ) fun j _ =>
      mul_nonneg (S.coeff_nonneg i j) (restrictLaw_nonneg f F j y)
    total := S.law_total
    supported := S.law_supported }
  obtain ⟨i,hi⟩ := S.covers q hn
  have hm : F.time q / x ∈ separationTimes k := by
    refine Set.mem_insert_of_mem _ ⟨div_pos (F.timeRange q).1 px,m,G,
      S.weak hf px rfl rfl (fun _ => rfl),i,
      (div_le_div_iff_of_pos_right px).mpr (S.clock_dominates hi.le),?_⟩
    change separatesRows (S.A i)
    rw [hi]
    exact hs
  rw [mul_comm]
  exact (div_le_iff₀ px).mp (le_csSup ⟨1,separationTimes_bounded k⟩ hm)

theorem restrict_separates {q : Fin (r+1)} (hi : Function.Injective f)
    (hs : separatesRows (F.V q)) : separatesRows (restrictSpace f F q) := by
  intro i j hij
  obtain ⟨v,hv,he⟩ := hs _ _ (hi.ne hij)
  exact ⟨restrictLinear f v,Submodule.mem_map_of_mem hv,he⟩

end
end Rigidity
