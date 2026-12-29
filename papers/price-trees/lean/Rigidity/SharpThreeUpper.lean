import Rigidity.PressGibbs
import Rigidity.EntropyTopology
import Rigidity.SeparationProof

/-! At three rows the diagonal test has at most three symbols before
separation and seven afterwards. Charges from all stages are integrated
without assuming the two splits occur at different times. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {r : ℕ}

def sharpThreeTime := (log 3 - 1) / (1 - log (7 / 3))

theorem sharpThree_seven : log 7 < 2 := by
  apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 7)).mpr
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  nlinarith [exp_one_gt_d9]

theorem sharpThree_den : 0 < 1 - log (7 / 3) := by
  rw [log_div (by norm_num) (by norm_num)]
  linarith [sharpThree_seven, log_three_gt_d9]

theorem sharpThree_time : sharpThreeTime ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨div_pos (by linarith [log_three_gt_d9]) sharpThree_den, ?_⟩
  rw [sharpThreeTime,div_lt_iff₀ sharpThree_den,log_div (by norm_num) (by norm_num)]
  linarith [sharpThree_seven]

theorem sharpThree_identity :
    (1 - sharpThreeTime) * (log 3 - 1) + sharpThreeTime * (log 7 - 2) = 0 := by
  have e : sharpThreeTime * (1 - log (7 / 3)) = log 3 - 1 :=
    div_mul_cancel₀ _ sharpThree_den.ne'
  rw [log_div (by norm_num) (by norm_num)] at e
  linarith

private theorem symbols (p : BitColumn 3 → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) (S : Finset (BitColumn 3))
    (hs : (fun _ => false) ∈ S)
    (hx : ∀ x, p x ≠ 0 → x ≠ (fun _ => true) → x ∈ S) :
    partitionEntropy p (fun x y => liftBits x - liftBits y ∈ diagonalLine 3) ≤
      log S.card := by
  let o : BitColumn 3 := fun _ => false
  let u : BitColumn 3 := fun _ => true
  let f (x : BitColumn 3) := if x = u then o else x
  let ν (x : BitColumn 3) : ℝ := if x ∈ S then 1 / S.card else 0
  let R (x y : BitColumn 3) := f x = y
  have hn : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_,hs⟩
  have hν (x) : 0 ≤ ν x := by unfold ν; split <;> positivity
  have hν1 : ∑ x, ν x = 1 := by
    simp [ν,one_div,hn.ne']
  have hm (x) (h : p x ≠ 0) : pressMixed ν R x = 1 / S.card := by
    have hf : f x ∈ S := by
      unfold f
      split
      · exact hs
      exact hx x h (by assumption)
    unfold pressMixed
    rw [sum_eq_single_of_mem (f x) (mem_univ _)]
    · simp [R,ν,hf]
    intro y _ hy
    simp [R,Ne.symm hy]
  have hq (x) : liftBits x - liftBits (f x) ∈ diagonalLine 3 := by
    unfold f
    split
    · rename_i he
      subst x
      apply Submodule.mem_span_singleton.mpr
      exact ⟨1,by ext; simp [liftBits,o,u]⟩
    simp
  have h := pressLogBound hp (coset_equiv (diagonalLine 3)) R hν (by
    rintro y x (rfl : f x = y) z (e : f z = f x)
    have hz := hq z
    rw [e] at hz
    simpa using (diagonalLine 3).sub_mem (hq x) hz) (by
      intro x hx'
      rw [hm x hx']; positivity)
  have e (x) : p x * log (pressMixed ν R x) = p x * (-log S.card) := by
    by_cases h : p x = 0
    · simp [h]
    rw [hm x h,one_div,log_inv]
  simp only [ht,hν1,mul_sub,e,sum_sub_distrib,← sum_mul] at h
  unfold partitionEntropy
  linarith

private theorem seven_symbols (F : EntropyFlag 3 r) (i : Fin (r+1)) :
    cosetEntropy F (fun _ => diagonalLine 3) i ≤ log 7 := by
  let S := (univ : Finset (BitColumn 3)).erase (fun _ => true)
  have hc : S.card = 7 := by simp [S,BitColumn]
  have h := symbols _ (F.nonneg i) (F.total i) S
    (mem_erase.mpr ⟨fun e => Bool.false_ne_true (congrFun e 0),mem_univ _⟩)
    (fun _ _ h => mem_erase.mpr ⟨h,mem_univ _⟩)
  rw [hc] at h
  exact_mod_cast h

private theorem three_symbols (F : EntropyFlag 3 r) (i : Fin (r+1))
    (hs : ¬ separatesRows (F.V i)) :
    cosetEntropy F (fun _ => diagonalLine 3) i ≤ log 3 := by
  unfold separatesRows at hs
  push Not at hs
  obtain ⟨a,b,hab,h⟩ := hs
  let S := ((univ : Finset (BitColumn 3)).filter fun x => x a = x b).erase (fun _ => true)
  have hc : S.card = 3 := by
    unfold S
    revert hab
    fin_cases a <;> fin_cases b <;> decide +kernel
  have h' := symbols _ (F.nonneg i) (F.total i) S
    (mem_erase.mpr ⟨fun e => Bool.false_ne_true (congrFun e 0),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    (fun x hp ht => mem_erase.mpr ⟨ht,mem_filter.mpr ⟨mem_univ _,by
      have e := h _ (by exact not_not.mp (mt (F.supported i x) hp))
      revert e
      unfold liftBits
      cases x a <;> cases x b <;> simp⟩⟩)
  rw [hc] at h'
  exact_mod_cast h'

private theorem three_rank (F : EntropyFlag 3 r) (i : Fin (r+1))
    (hs : separatesRows (F.V i)) :
    2 ≤ rankCost F (fun _ => diagonalLine 3) i := by
  obtain ⟨x,hx,hn⟩ : ∃ x, liftBits x ∈ F.V i ∧ liftBits x ∉ diagonalLine 3 := by
    by_contra! h
    apply (F.aboveDiagonal i).not_ge
    rw [←F.generated i]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    exact h x hx
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt x (by simp)
  let U := diagonalLine 3 ⊔ Submodule.span ℚ {liftBits x}
  have hd : diagonalLine 3 < U :=
    lt_of_le_not_ge le_sup_left (fun h => hn (h ((show Submodule.span ℚ {liftBits x} ≤ U from le_sup_right) (Submodule.subset_span (by simp)))))
  have hl : U < F.V i := by
    apply lt_of_le_not_ge (sup_le (F.aboveDiagonal i).le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    intro h
    obtain ⟨v,hv,hne⟩ := hs a b ne
    obtain ⟨w,hw,y,hy,rfl⟩ := Submodule.mem_sup.mp (h hv)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact hne (by simp [liftBits,eq])
  have h₁ := Submodule.finrank_lt_finrank_of_lt hd
  have h₂ := Submodule.finrank_lt_finrank_of_lt hl
  unfold rankCost
  exact_mod_cast (show 2 ≤ finrank ℚ (F.V i) - finrank ℚ (diagonalLine 3) by omega)


private theorem gain (F : EntropyFlag 3 r) (i : Fin (r+1)) :
    cosetEntropy F (fun _ => diagonalLine 3) i - rankCost F (fun _ => diagonalLine 3) i ≤
      log 3 - 1 := by
  by_cases hs : separatesRows (F.V i)
  · linarith [seven_symbols F i,three_rank F i hs,sharpThree_seven,log_three_gt_d9]
  have h : 1 ≤ rankCost F (fun _ => diagonalLine 3) i := by
    have he := Submodule.finrank_lt_finrank_of_lt (F.aboveDiagonal i)
    unfold rankCost
    exact_mod_cast (show 1 ≤ finrank ℚ (F.V i) - finrank ℚ (diagonalLine 3) by omega)
  linarith [three_symbols F i hs]

theorem sharpThree_upper : separationThreshold 3 ≤ sharpThreeTime := by
  apply csSup_le ⟨0,Set.mem_insert _ _⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|⟨_,r,F,hf,q,hq,hs⟩
  · exact sharpThree_time.1.le
  let W := fun _ : Fin (r+1) => diagonalLine 3
  have h := hf W ⟨monotone_const,fun i => ⟨le_rfl,(F.aboveDiagonal i).le⟩⟩
  have h1 : (∑ i, stageLength F 0 i) = F.time 0 := by
    simpa using pressStage_sum F 0 0
  have h3 : (∑ i, (1 - log (7 / 3)) * (if q ≤ i then stageLength F 0 i else 0)) ≤
      (∑ i, (log 3 - 1) * stageLength F 0 i) - entropySurplus F W 0 := by
    unfold entropySurplus
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have hd := pressStage_nonneg (F.timeRange (Fin.last r)).1 i
    have hh : cosetEntropy F W i ≤ log 7 := seven_symbols F i
    split
    · rename_i hi
      have hr : 2 ≤ rankCost F W i := three_rank F i (by
        intro u v huv
        obtain ⟨x,hx,he⟩ := hs u v huv
        exact ⟨x,F.growing.monotone hi hx,he⟩)
      rw [log_div (by norm_num) (by norm_num)]
      linarith [mul_le_mul_of_nonneg_left hh hd, mul_le_mul_of_nonneg_left hr hd]
    have e : cosetEntropy F W i - rankCost F W i ≤ log 3 - 1 := gain F i
    linarith [mul_le_mul_of_nonneg_left e hd]
  rw [←mul_sum,←mul_sum,pressStage_sum,sub_zero,h1] at h3
  apply hq.trans
  rw [sharpThreeTime,le_div_iff₀ sharpThree_den]
  linarith [mul_le_mul_of_nonneg_left (F.timeRange 0).2
    (show 0 ≤ log 3 - 1 by linarith [log_three_gt_d9])]

end
end Rigidity
