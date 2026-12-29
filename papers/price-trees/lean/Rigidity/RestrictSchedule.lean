import Rigidity.RestrictProjection

/-! Enumerate the distinct nonconstant projected spaces. The time attached
to a space is its first occurrence in the original flag. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}

structure RestrictSchedule (f : Fin k → Fin n) (F : EntropyFlag n r) (m : ℕ) where
  A : Fin (m+1) → RowSpace k
  grows : StrictMono A
  strict : ∀ i, diagonalLine k < A i
  occurs : ∀ i, ∃ j, restrictSpace f F j = A i
  covers : ∀ j, diagonalLine k < restrictSpace f F j → ∃ i, A i = restrictSpace f F j

variable {f : Fin k → Fin n} {F : EntropyFlag n r}

theorem restrictSchedule_exists {q : Fin (r+1)} (hn : diagonalLine k < restrictSpace f F q) :
    ∃ m, Nonempty (RestrictSchedule f F m) := by
  let D := restrictSpace f F
  let S := univ.filter fun j => diagonalLine k < D j
  let U := S.image (fun i => finrank ℚ (D i))
  have hne : 0 < U.card := card_pos.mpr
    ⟨_,mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_univ _,hn⟩,rfl⟩⟩
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hne.ne'
  let g := U.orderEmbOfFin hm
  have he (i : Fin (m+1)) : ∃ j ∈ S, finrank ℚ (D j) = g i :=
    mem_image.mp (U.orderEmbOfFin_mem hm i)
  choose v hv hdim using he
  have hd : Monotone D := restrictSpace_mono f F
  have hm' : StrictMono (fun i => D (v i)) := by
    intro i j hij
    have d : finrank ℚ (D (v i)) < finrank ℚ (D (v j)) := by
      rw [hdim,hdim]; exact g.strictMono hij
    have ne : ¬ D (v j) ≤ D (v i) := fun h => d.not_ge (Submodule.finrank_mono h)
    exact lt_of_le_not_ge (hd (le_of_not_gt (fun e => ne (hd e.le)))) ne
  refine ⟨m,⟨⟨_,hm',fun i => (mem_filter.mp (hv i)).2,fun i => ⟨v i,rfl⟩,?_⟩⟩⟩
  intro j hj
  have hx : finrank ℚ (D j) ∈ Set.range g := by
    rw [show Set.range g = _ from U.range_orderEmbOfFin hm]
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  obtain ⟨i,hi⟩ := hx
  have e := (hdim i).trans hi
  refine ⟨i,?_⟩
  rcases le_total (v i) j with h|h
  · exact (hd h).eq_or_lt.resolve_right fun a => (Submodule.finrank_lt_finrank_of_lt a).ne e
  exact ((hd h).eq_or_lt.resolve_right fun a =>
    (Submodule.finrank_lt_finrank_of_lt a).ne e.symm).symm

open RestrictSchedule

variable (S : RestrictSchedule f F m) {x : ℝ}

def RestrictSchedule.piece (i : Fin (m+1)) (j : Fin (r+1)) :=
  if restrictSpace f F j = S.A i then stageLength F 0 j else 0

def RestrictSchedule.length (i : Fin (m+1)) := ∑ j, S.piece i j

def RestrictSchedule.clock (i : Fin (m+1)) :=
  ∑ j, if S.A i ≤ restrictSpace f F j then stageLength F 0 j else 0

theorem RestrictSchedule.piece_nonneg (i j) : 0 ≤ S.piece i j := by
  unfold piece; split
  · exact pressStage_nonneg (F.timeRange _).1 _
  exact le_rfl

theorem RestrictSchedule.length_pos (i) : 0 < S.length i := by
  obtain ⟨j,hj⟩ := S.occurs i
  refine sum_pos' (fun l _ => S.piece_nonneg i l) ⟨j,mem_univ _,?_⟩
  rw [piece,ite_eq_left hj,stageLength]
  apply sub_pos.mpr
  split
  · exact F.descending (show j < _ from Nat.lt_succ_self j.val)
  exact (F.timeRange _).1

theorem RestrictSchedule.clock_repr (i : Fin (m+1)) :
    ∃ j, S.A i ≤ restrictSpace f F j ∧ S.clock i = F.time j := by
  let t := univ.filter (fun j => S.A i ≤ restrictSpace f F j)
  obtain ⟨q,hq⟩ := S.occurs i
  have hne : t.Nonempty := ⟨q,mem_filter.mpr ⟨mem_univ _,hq.ge⟩⟩
  let j := t.min' hne
  have h := (mem_filter.mp (t.min'_mem hne)).2
  refine ⟨j,h,?_⟩
  have eq (l) : S.A i ≤ restrictSpace f F l ↔ j ≤ l :=
    ⟨fun ha => t.min'_le l (mem_filter.mpr ⟨mem_univ _,ha⟩),
      fun ha => h.trans (restrictSpace_mono f F ha)⟩
  simpa [clock,eq] using (pressStage_sum F 0 j) -- time of the first appearance

theorem RestrictSchedule.clock_dominates {i : Fin (m+1)} {j} (h : S.A i ≤ restrictSpace f F j) :
    F.time j ≤ S.clock i := by
  rw [← sub_zero (F.time j),←pressStage_sum F 0 j]
  refine sum_le_sum fun t _ => ?_
  by_cases ht : j ≤ t
  · simp [ht,h.trans (restrictSpace_mono f F ht)]
  rw [ite_eq_right ht]
  split
  · exact pressStage_nonneg (F.timeRange _).1 _
  exact le_rfl

theorem RestrictSchedule.clock_descending : StrictAnti S.clock := by
  intro i j hij
  obtain ⟨q,hq⟩ := S.occurs i
  unfold clock
  refine sum_lt_sum ?_ ⟨q,mem_univ _,?_⟩
  · intro l _
    by_cases h : S.A j ≤ restrictSpace f F l
    · simp [h,(S.grows hij).le.trans h]
    rw [ite_eq_right h]
    split
    · exact pressStage_nonneg (F.timeRange _).1 _
    exact le_rfl
  rw [hq,ite_eq_right (S.grows hij).not_ge,ite_eq_left le_rfl,stageLength]
  apply sub_pos.mpr
  split
  · exact F.descending (show q < _ from Nat.lt_succ_self q.val)
  exact (F.timeRange _).1

theorem RestrictSchedule.clock_length {G : EntropyFlag k m} (ht : ∀ i, G.time i = S.clock i / x)
    (i : Fin (m+1)) : stageLength G 0 i = S.length i / x := by
  unfold stageLength
  rw [ht]
  split
  · rename_i hi
    let u : Fin (m+1) := ⟨i.val+1,by omega⟩
    rw [ht,← sub_div]
    apply congrArg (· / x)
    unfold clock length
    rw [←sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have eq : S.A u ≤ restrictSpace f F t ↔
        S.A i ≤ restrictSpace f F t ∧ restrictSpace f F t ≠ S.A i := by
      refine ⟨fun h => ⟨(S.grows (show i < u from Nat.lt_succ_self _)).le.trans h,
        (lt_of_lt_of_le (S.grows (show i < u from Nat.lt_succ_self _)) h).ne'⟩,?_⟩
      rintro ⟨e,ne⟩
      obtain ⟨l,el⟩ := S.covers t ((S.strict i).trans_le e)
      rw [←el] at e ne ⊢
      exact S.grows.monotone (show u ≤ l from S.grows.lt_iff_lt.mp (lt_of_le_of_ne e (Ne.symm ne)))
    unfold piece
    change _ - (if S.A u ≤ _ then _ else _) = _
    simp only [eq]
    by_cases h : restrictSpace f F t = S.A i <;> simp [h]
  rw [sub_zero]
  apply congrArg (· / x)
  unfold clock length
  refine sum_congr rfl fun t _ => ?_
  have eq : S.A i ≤ restrictSpace f F t ↔ restrictSpace f F t = S.A i := by
    refine ⟨fun h => ?_,fun h => h.ge⟩
    obtain ⟨l,el⟩ := S.covers t ((S.strict i).trans_le h)
    have il : i ≤ l := S.grows.le_iff_le.mp (h.trans_eq el.symm)
    exact el.symm.trans (congrArg S.A (show l = i by omega))
  simp [eq,piece]

end
end Rigidity
