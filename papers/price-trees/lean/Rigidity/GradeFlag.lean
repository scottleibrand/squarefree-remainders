import Rigidity.GradeRows

/-! From graded subspace budgets to the literal strict entropy tests.
Each test is mapped by the split coordinates. Rank loss and the coset
partition are unchanged because the test contains the diagonal. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
open Module
variable {k r : ℕ} (G : GradeData k r)

def gradeTime (i : Fin (r+1)) := G.b + ∑ j, if i ≤ j then G.w j else 0

theorem gradeTime_desc (hw : ∀ i, 0 < G.w i) : StrictAnti (gradeTime G) := by
  intro i j hij
  unfold gradeTime
  apply add_lt_add_right
  refine sum_lt_sum ?_ ⟨i,mem_univ _,by simp [hij.not_ge,hw i]⟩
  intro t _
  by_cases ht : j ≤ t
  · simp [ht,hij.le.trans ht]
  simp only [ht,↓reduceIte]
  split <;> simp [G.hw]

theorem gradeTime_last (hw : ∀ i, 0 < G.w i) : G.b < gradeTime G (Fin.last r) := by
  unfold gradeTime
  apply lt_add_of_pos_right
  refine sum_pos' (fun j _ => ?_) ⟨Fin.last r,mem_univ _,by simp [hw]⟩
  split <;> simp [G.hw]

theorem gradeTime_length {F : EntropyFlag k r} (hf : F.time = gradeTime G) (i : Fin (r+1)) :
    stageLength F G.b i = G.w i := by
  unfold stageLength
  rw [hf]
  split
  · rename_i h
    let i' : Fin (r+1) := ⟨i.val+1,Nat.succ_lt_succ h⟩
    change gradeTime G i - gradeTime G i' = _
    unfold gradeTime
    rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · have hn : ¬ i' ≤ i := by simp [i',Fin.le_def]
      simp [hn]
    intro j _ hj
    have he : i ≤ j ↔ i' ≤ j := by
      have hne : j.val ≠ i.val := fun he => hj (Fin.ext he)
      change i.val ≤ j.val ↔ i.val+1 ≤ j.val
      omega
    simp [he]
  rename_i h
  unfold gradeTime
  rw [add_sub_cancel_left,sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  have hn : ¬i ≤ j := by omega
  simp [hn]

private theorem map_above {U : RowSpace k} (hd : diagonalLine k ≤ U) :
    ((U.map (finiteRead G.L)).comap (finiteRead G.L)) = U := by
  rw [Submodule.comap_map_eq,finiteRead_ker,sup_eq_left.mpr hd]

private theorem map_rank {U : RowSpace k} (hd : diagonalLine k ≤ U) :
    finrank ℚ U = finrank ℚ (U.map (finiteRead G.L)) + finrank ℚ (finiteRead G.L).ker :=
  (congrArg (fun V : RowSpace k => finrank ℚ V) (map_above G hd).symm).trans
    (read_rank G.L _)

private theorem map_cosets {U : RowSpace k} (hd : diagonalLine k ≤ U) :
    sameCoset (letters G.L) (U.map (finiteRead G.L)) =
      (fun x y => liftBits x - liftBits y ∈ U) := by
  funext x y
  apply propext
  change finiteRead G.L (liftBits x) - finiteRead G.L (liftBits y) ∈ U.map (finiteRead G.L) ↔ _
  rw [← map_sub,← Submodule.mem_comap,map_above G hd]

theorem grade_strict {F : EntropyFlag k r} (hv : F.V = gradeRows G)
    (hl : F.law = G.q) (hf : F.time = gradeTime G)
    (hw : ∀ i, 0 < G.w i) (hb : 0 < G.b) : strictEntropy F G.b := by
  refine ⟨hb,hf.symm ▸ gradeTime_last G hw,?_⟩
  intro W ht hn
  let U := fun i => (W i).map (finiteRead G.L)
  have hm : Monotone U := fun _ _ h => Submodule.map_mono (ht.1 h)
  have hv' (i) : (F.V i).map (finiteRead G.L) = axesPath G.A i := by
    rw [hv]
    exact Submodule.map_comap_eq_of_surjective (read_onto G.L) _
  have hu : U ≤ axesPath G.A := fun i => (Submodule.map_mono (ht.2 i).2).trans_eq (hv' i)
  have hd (i) : rankCost F W i = (finrank ℚ (axesPath G.A i) : ℝ) - finrank ℚ (U i) := by
    unfold rankCost
    rw [map_rank G (F.aboveDiagonal i).le,map_rank G (ht.2 i).1,hv' i,Nat.add_sub_add_right]
    exact Nat.cast_sub (Submodule.finrank_mono (hu i))
  have he : U ≠ axesPath G.A := by
    obtain ⟨i,hi⟩ := hn
    intro h
    rw [hd,h,sub_self] at hi
    exact (lt_irrefl _) hi
  have h := graded_minimum G U hm hu he
  have hs : ∑ i, G.w i * stageBudget G i (U i) ≤
      entropySurplus F W G.b + ∑ i, G.w i * stageBudget G i (axesPath G.A i) := by
    unfold entropySurplus
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h₁ : quotH (G.q i) (letters G.L) (U i) = cosetEntropy F W i := by
      rw [cosetEntropy,hl,quotH,map_cosets G (ht.2 i).1]
    have h₂ : quotH (G.q i) (letters G.L) (axesPath G.A i) = cosetEntropy F F.V i := by
      rw [←hv' i,cosetEntropy,hl,quotH,map_cosets G (F.aboveDiagonal i).le]
    rw [gradeTime_length G hf,← mul_add,hd,stageBudget,stageBudget,h₁,h₂]
    exact mul_le_mul_of_nonneg_left (by linarith [cosetEntropy_nonneg F F.V i]) (G.hw i)
  unfold pathBudget at h
  rw [hd,mul_sub]
  linarith only [h,hs]


theorem grade_endpoint (hg : StrictMono G.A) (h0 : (G.A 0).Nonempty)
    (he : G.A (Fin.last r) = univ) (hw : ∀ i, 0 < G.w i) (hb : 0 < G.b)
    (ht : (∑ i, G.w i) ≤ 1 - G.b) : G.b ∈ strictSplitEndpoints k := by
  have hr (i) : gradeTime G i ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨hb.trans_le ((gradeTime_last G hw).le.trans
      ((gradeTime_desc G hw).antitone (Fin.le_last i))),?_⟩
    have h : (∑ j, if i ≤ j then G.w j else 0) ≤ ∑ j, G.w j := by
      refine sum_le_sum fun j _ => ?_
      split <;> simp [G.hw]
    unfold gradeTime
    linarith only [h,ht]
  let F : EntropyFlag k r := {
    V := gradeRows G
    aboveDiagonal := gradeRows_diagonal G h0
    growing := gradeRows_growing G hg
    generated := gradeRows_generated G he
    time := gradeTime G
    timeRange := hr
    descending := gradeTime_desc G hw
    law := G.q
    nonneg := fun i => (G.hq i).1.1
    total := fun i => (G.hq i).1.2
    supported := fun i x => (G.hq i).2.1 x }
  obtain ⟨M,hM⟩ := gradeRows_prefix G he
  refine ⟨r,F,M,hM,grade_strict G rfl rfl rfl hw hb,?_⟩
  change separatesRows (gradeRows G _)
  rw [gradeRows_top G he]
  intro i j hij
  refine ⟨Pi.single i 1,Submodule.mem_top,?_⟩
  simp [hij.symm]

end
end Rigidity
