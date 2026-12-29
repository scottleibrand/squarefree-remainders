import Rigidity.SharpThreeCube

/-! The separation optimizer at three rows is attained. Weak entropy
is tested against every nested pair of rational subspaces. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section

def sharpThreeFlag : EntropyFlag 3 1 where
  V := ![sharpThreePlane, ⊤]
  aboveDiagonal i := by
    fin_cases i
    · exact sharpThree_between.1
    exact sharpThree_between.1.trans sharpThree_between.2
  growing := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact sharpThree_between.2 | exact absurd h (by decide)
  generated i := by
    refine sharpThree_generated ?_
    fin_cases i <;> simp
  time := ![1,sharpThreeTime]
  timeRange i := by
    fin_cases i
    · exact ⟨zero_lt_one,le_rfl⟩
    exact ⟨sharpThree_time.1,sharpThree_time.2.le⟩
  descending := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact sharpThree_time.2 | exact absurd h (by decide)
  law := ![sharpThreeLaw sharpThreeSmall, sharpThreeLaw sharpThreeColumn]
  nonneg i x := by
    have h {n : ℕ} (q : Fin n → BitColumn 3) : 0 ≤ sharpThreeLaw q x := by
      unfold sharpThreeLaw finitePush
      exact sum_nonneg fun _ _ => by positivity
    fin_cases i
    · exact h sharpThreeSmall
    exact h sharpThreeColumn
  total i := by
    fin_cases i
    · exact sharpThree_total (by decide) sharpThreeSmall
    exact sharpThree_total (by decide) sharpThreeColumn
  supported i x hx := by
    fin_cases i
    · exact sharpThree_plane_support x hx
    exact (hx trivial).elim

private theorem first_test {W : Fin 2 → RowSpace 3} (h : subflagTest sharpThreeFlag W) :
    0 ≤ cosetEntropy sharpThreeFlag W 0 - rankCost sharpThreeFlag W 0 := by
  obtain ⟨hd,hv⟩ := h.2 0
  change W 0 ≤ sharpThreePlane at hv
  obtain ⟨rd,rv,_⟩ := sharpThree_dims
  rcases eq_or_lt_of_le hd with he|he
  · have hq : cosetEntropy sharpThreeFlag W 0 = log 3 := by
      unfold cosetEntropy
      rw [←he]
      exact sharpThree_small_entropy
    rw [hq]
    change 0 ≤ log 3 - ((finrank ℚ sharpThreePlane - finrank ℚ (W 0):ℕ):ℝ)
    rw [←he,rv,rd]
    norm_num
    linarith [log_three_gt_d9]
  have hh := Submodule.finrank_lt_finrank_of_lt he
  have hz := Submodule.finrank_mono hv
  have e : rankCost sharpThreeFlag W 0 = 0 := by
    change ((finrank ℚ sharpThreePlane - finrank ℚ (W 0):ℕ):ℝ) = 0
    exact_mod_cast (show finrank ℚ sharpThreePlane - finrank ℚ (W 0) = 0 by omega)
  rw [e,sub_zero]
  exact cosetEntropy_nonneg _ _ _

private theorem second_test {W : Fin 2 → RowSpace 3} (h : subflagTest sharpThreeFlag W)
    (he : diagonalLine 3 < W 1) :
    0 ≤ cosetEntropy sharpThreeFlag W 1 - rankCost sharpThreeFlag W 1 := by
  obtain ⟨rd,_,rt⟩ := sharpThree_dims
  rcases eq_or_lt_of_le (le_top : W 1 ≤ ⊤) with ht|ht
  · have e : rankCost sharpThreeFlag W 1 = 0 := by
      change ((finrank ℚ (⊤ : RowSpace 3) - finrank ℚ (W 1):ℕ):ℝ) = 0
      rw [ht,Nat.sub_self,Nat.cast_zero]
    rw [e,sub_zero]
    exact cosetEntropy_nonneg _ _ _
  have hh := Submodule.finrank_lt_finrank_of_lt he
  have hz := Submodule.finrank_lt_finrank_of_lt ht
  have e : rankCost sharpThreeFlag W 1 = 1 := by
    change ((finrank ℚ (⊤ : RowSpace 3) - finrank ℚ (W 1):ℕ):ℝ) = 1
    exact_mod_cast (show finrank ℚ (⊤ : RowSpace 3) - finrank ℚ (W 1) = 1 by omega)
  rw [e]
  exact sub_nonneg.mpr (sharpThree_project (W 1) (h.2 1).1 ht).le

theorem sharpThree_weak : weakEntropy sharpThreeFlag := by
  intro W h
  have hu : entropySurplus sharpThreeFlag W 0 =
      (1-sharpThreeTime)*(cosetEntropy sharpThreeFlag W 0 - rankCost sharpThreeFlag W 0) +
      sharpThreeTime*(cosetEntropy sharpThreeFlag W 1 - rankCost sharpThreeFlag W 1) := by
    rw [entropySurplus,Fin.sum_univ_two]
    have h0 : stageLength sharpThreeFlag 0 0 = 1 - sharpThreeTime := rfl
    have h1 : stageLength sharpThreeFlag 0 1 = sharpThreeTime :=
      sub_zero sharpThreeTime
    rw [h0,h1]
  rw [hu]
  rcases eq_or_lt_of_le (h.2 1).1 with he|he
  · have he' := le_antisymm (h.1 (show (0:Fin 2) ≤ 1 by decide) |>.trans he.ge) (h.2 0).1
    have h0 : cosetEntropy sharpThreeFlag W 0 = log 3 := by
      unfold cosetEntropy
      rw [he']
      exact sharpThree_small_entropy
    have h1 : cosetEntropy sharpThreeFlag W 1 = log 7 := by
      unfold cosetEntropy
      rw [←he]
      exact sharpThree_full_entropy
    rw [h0,h1]
    have e : rankCost sharpThreeFlag W 0 = 1 ∧ rankCost sharpThreeFlag W 1 = 2 := by
      obtain ⟨rd,rv,rt⟩ := sharpThree_dims
      change ((finrank ℚ sharpThreePlane - finrank ℚ (W 0):ℕ):ℝ) = 1 ∧
        ((finrank ℚ (⊤ : RowSpace 3) - finrank ℚ (W 1):ℕ):ℝ) = 2
      rw [he',←he,rd,rv,rt]
      norm_num
    rw [e.1,e.2,sharpThree_identity]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr sharpThree_time.2.le) (first_test h))
    (mul_nonneg sharpThree_time.1.le (second_test h he))

theorem sharpThree_attained : sharpThreeTime ∈ separationTimes 3 := by
  refine Set.mem_insert_of_mem _ ⟨sharpThree_time.1,1,sharpThreeFlag,sharpThree_weak,
    1,le_rfl,?_⟩
  intro i j hij
  refine ⟨fun u => if u = i then 1 else 0,trivial,?_⟩
  simp [Ne.symm hij]

theorem sharpThree : separationThreshold 3 = (log 3 - 1) / (1 - log (7 / 3)) :=
  le_antisymm sharpThree_upper (le_csSup ⟨1,separationTimes_bounded 3⟩ sharpThree_attained)

end
end Rigidity
