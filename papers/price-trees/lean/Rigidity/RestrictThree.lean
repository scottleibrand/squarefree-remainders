import Rigidity.PressGibbs
import Rigidity.EntropyTopology

/-! A strict contraction at three rows. The diagonal test costs two
ranks after separation, but has only seven possible symbols. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {j k n r m : ℕ}

private theorem three_symbols (p : BitColumn 3 → ℝ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∑ x, p x = 1) :
    partitionEntropy p (fun x y => liftBits x - liftBits y ∈ diagonalLine 3) ≤ log 7 := by
  let o : BitColumn 3 := fun _ => false
  let u : BitColumn 3 := fun _ => true
  let f (x : BitColumn 3) := if x = u then o else x
  let ν (x : BitColumn 3) : ℝ := if x = u then 0 else 1 / 7
  let R (x y : BitColumn 3) := f x = y
  have hν (x) : 0 ≤ ν x := by unfold ν; split <;> norm_num
  have hν1 : ∑ x, ν x = 1 := by
    have he (x) : ν x = 1/7 - (if x = u then 1/7 else 0) := by unfold ν; split <;> ring
    simp_rw [he]
    norm_num [sum_sub_distrib,BitColumn,Fintype.card_fun]
  have hf (x) : f x ≠ u := by
    have ne : o ≠ u := fun e => Bool.false_ne_true (congrFun e 0)
    unfold f; split <;> assumption
  have hm (x) : pressMixed ν R x = 1/7 := by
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
      intro x _
      rw [hm]; norm_num)
  simp only [ht,hν1,hm,one_div,log_inv,mul_sub,sum_sub_distrib,← sum_mul] at h
  unfold partitionEntropy
  linarith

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

theorem threshold_three_lt_one : separationThreshold 3 < 1 := by
  refine lt_of_le_of_lt (b := log 7 / 2) ?_ ?_
  · apply csSup_le ⟨0,Set.mem_insert _ _⟩
    intro a ha
    have hp : 0 ≤ log 7 := log_nonneg (by norm_num)
    rcases Set.mem_insert_iff.mp ha with rfl|⟨_,r,F,hf,q,hq,hs⟩
    · positivity
    let W := fun _ : Fin (r+1) => diagonalLine 3
    have h := hf W ⟨monotone_const,fun i => ⟨le_rfl,(F.aboveDiagonal i).le⟩⟩
    have h1 : (∑ i, stageLength F 0 i) = F.time 0 := by
      simpa using pressStage_sum F 0 0
    have h2 : 2 * F.time q ≤ log 7 * F.time 0 := by
      have h3 : (∑ i, 2 * (if q ≤ i then stageLength F 0 i else 0)) ≤
          (∑ i, log 7 * stageLength F 0 i) - entropySurplus F W 0 := by
        unfold entropySurplus
        rw [← sum_sub_distrib]
        refine sum_le_sum fun i _ => ?_
        have hh : cosetEntropy F W i ≤ log 7 := three_symbols _ (F.nonneg i) (F.total i)
        have hd := pressStage_nonneg (F.timeRange (Fin.last r)).1 i
        split
        · rename_i hi
          have hr : 2 ≤ rankCost F W i := three_rank F i (by
            intro u v huv
            obtain ⟨x,hx,he⟩ := hs u v huv
            exact ⟨x,F.growing.monotone hi hx,he⟩)
          nlinarith [mul_nonneg hd (sub_nonneg.mpr hh),mul_nonneg hd (sub_nonneg.mpr hr)]
        · have hr : 0 ≤ rankCost F W i := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd (sub_nonneg.mpr hh),mul_nonneg hd hr]
      rw [←mul_sum,←mul_sum,pressStage_sum,sub_zero,h1] at h3
      linarith
    nlinarith [(F.timeRange 0).2]
  · have he : log 7 < 2 := by
      apply (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 7)).mpr
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [exp_one_gt_d9]
    linarith

end
end Rigidity
