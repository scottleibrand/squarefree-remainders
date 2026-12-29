import Rigidity.ConvDelayInputs

/-! Choosing a continuous amount of mass to erase at a bottom vertex
without breaking the chain of retained subtrees. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w : Fin k → ℝ} {μ : DelayCell k → ℝ}
    {v : Slot k} {h : DelayScores k}

def eraseCell (v : Slot k) (s : DelayCell k) : DelayCell k := (s.1,s.2.erase v)

def cellDrop (L : SplitRows k) (v : Slot k) (μ : DelayCell k → ℝ)
    (x : ℝ) (s : DelayCell k) :=
  if v ∈ s.2 ∧ splitBottom L v s.2 then
    μ s * min 1 (max 0 (x - s.2.card)) else 0

theorem cellDrop_bound (hμ : delayWeights L w μ) (v : Slot k) (x : ℝ) (s : DelayCell k) :
    0 ≤ cellDrop L v μ x s ∧ cellDrop L v μ x s ≤ μ s := by
  have h0 := hμ.1 s
  unfold cellDrop
  split
  · exact ⟨mul_nonneg h0 (le_min zero_le_one (le_max_left _ _)),
      mul_le_of_le_one_right h0 (min_le_left _ _)⟩
  exact ⟨le_rfl,h0⟩

theorem cellDrop_pos {x : ℝ} {s : DelayCell k}
    (hμ : delayWeights L w μ) (hd : 0 < cellDrop L v μ x s) :
    0 < μ s ∧ v ∈ s.2 ∧ splitBottom L v s.2 ∧ (s.2.card:ℝ) < x := by
  have hp := hd.trans_le (cellDrop_bound hμ v x s).2
  unfold cellDrop at hd
  split at hd
  · refine ⟨hp,‹_ ∧ _›.1,‹_ ∧ _›.2,?_⟩
    by_contra! hn
    rw [max_eq_left (sub_nonpos.mpr hn),min_eq_right zero_le_one,mul_zero] at hd
    exact lt_irrefl _ hd
  exact (lt_irrefl _ hd).elim

theorem cellDrop_full {s : DelayCell k} {x : ℝ}
    (hv : v ∈ s.2) (he : splitBottom L v s.2) (hx : s.2.card + 1 ≤ x) :
    cellDrop L v μ x s = μ s := by
  unfold cellDrop
  rw [ite_eq_left ⟨hv,he⟩,min_eq_left (le_trans (by linarith : 1 ≤ x-s.2.card)
    (le_max_right _ _)),mul_one]

theorem cellDrop_value (hμ : delayWeights L w μ) (hh : erasureLaws L h) (v : Slot k)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ ∑ s, μ s * delayValue h s v) :
    ∃ x, ∑ s, cellDrop L v μ x s * delayValue h s v = a := by
  let f (x : ℝ) := ∑ s, cellDrop L v μ x s * delayValue h s v
  have hf : Continuous f := by
    refine continuous_finsetSum _ fun s _ => Continuous.mul ?_ continuous_const
    unfold cellDrop
    split <;> fun_prop
  have hz : f 0 = 0 := by
    apply sum_eq_zero
    intro s _
    simp [cellDrop]
  have hu : a ≤ f k := by
    refine ha'.trans (sum_le_sum fun s _ => ?_)
    by_cases hpos : 0 < μ s
    · by_cases hv : v ∈ s.2
      · by_cases he : splitBottom L v s.2
        · have hk : s.2.card ≤ k-1 := by simpa [Slot] using card_le_univ s.2
          have h1 : s.2.card + 1 ≤ k := by have := v.isLt; omega
          rw [cellDrop_full hv he (by exact_mod_cast h1 : (s.2.card:ℝ) + 1 ≤ k)]
        · have hn := (hh _ _ (hμ.2.2.1 s hpos) v hv).2 he
          simp [cellDrop,he,delayValue,hv]
          exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr hn)
      · simp [delayValue,hv]
    · have h0 := le_antisymm (not_lt.mp hpos) (hμ.1 s)
      simp [cellDrop,h0]
  exact intermediate_value_univ 0 (k:ℝ) hf ⟨hz.symm ▸ ha,hu⟩

theorem erased_nested {s t : DelayCell k} {x : ℝ}
    (hμ : delayWeights L w μ) (hs : 0 < cellDrop L v μ x s)
    (ht : cellDrop L v μ x t < μ t) :
    (eraseCell v s).2 ⊆ t.2 ∨ t.2 ⊆ (eraseCell v s).2 := by
  obtain ⟨hp,hv,he,hc⟩ := cellDrop_pos hμ hs
  have ht' := (cellDrop_bound hμ v x t).1.trans_lt ht
  rcases hμ.2.2.2 s hp t ht' with h | h
  · exact Or.inl ((erase_subset _ _).trans h)
  by_cases hm : v ∈ t.2
  · have he' : splitBottom L v t.2 := fun i hi => he i (h hi)
    have hlt : t.2.card + 1 > x := lt_of_not_ge (fun h1 =>
      ht.ne (cellDrop_full hm he' h1))
    have hp' : s.2.card < t.2.card + 1 := by exact_mod_cast hc.trans hlt
    exact Or.inl ((erase_subset _ _).trans (eq_of_subset_of_card_le h (by omega)).symm.subset)
  exact Or.inr (subset_erase.mpr ⟨h,hm⟩)


def eraseWeights (L : SplitRows k) (v : Slot k) (μ : DelayCell k → ℝ) (x : ℝ)
    (t : DelayCell k) :=
  μ t - cellDrop L v μ x t + ∑ s, if eraseCell v s = t then cellDrop L v μ x s else 0

theorem eraseWeights_eval (L : SplitRows k) (v : Slot k) (μ : DelayCell k → ℝ)
    (x : ℝ) (F : DelayCell k → ℝ) :
    ∑ s, eraseWeights L v μ x s * F s =
      (∑ s, μ s * F s) + ∑ s, cellDrop L v μ x s * (F (eraseCell v s) - F s) := by
  simp only [eraseWeights,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,sum_mul,mul_sub]
  rw [sum_comm (f := fun t s => (if eraseCell v s = t then cellDrop L v μ x s else 0) * F t)]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  ring

private theorem eraseWeights_pos {x : ℝ} {s : DelayCell k}
    (hs : 0 < eraseWeights L v μ x s) :
    cellDrop L v μ x s < μ s ∨ ∃ t, 0 < cellDrop L v μ x t ∧ s = eraseCell v t := by
  by_contra! bad
  have ht : (∑ t, if eraseCell v t = s then cellDrop L v μ x t else 0) ≤ 0 := by
    apply sum_nonpos
    intro t _
    split
    · exact not_lt.mp fun ht => bad.2 t ht ‹_ = _›.symm
    exact le_rfl
  unfold eraseWeights at hs
  linarith [bad.1]

private theorem projectedSum (μ : DelayCell k → ℝ) (i : Fin k) :
    ∑ s, μ s * (if s.1 = i then 1 else 0) = ∑ A, μ (i,A) := by
  rw [Fintype.sum_prod_type]
  simp only [mul_ite,mul_zero,mul_one]
  rw [sum_comm]
  simp

theorem eraseWeights_valid (hμ : delayWeights L w μ) (v : Slot k) (x : ℝ) :
    delayWeights L w (eraseWeights L v μ x) := by
  refine ⟨fun s => ?_, fun i => ?_, ?_, ?_⟩
  · refine add_nonneg (sub_nonneg.mpr (cellDrop_bound hμ v x s).2) (sum_nonneg fun t _ => ?_)
    split
    · exact (cellDrop_bound hμ v x t).1
    · exact le_rfl
  · rw [← projectedSum,eraseWeights_eval,projectedSum,hμ.2.1]
    rw [add_eq_left]
    exact sum_eq_zero fun s _ => by by_cases he : s.1 = i <;> simp [eraseCell,he]
  · intro s hs
    rcases eraseWeights_pos hs with hl | ⟨t,ht,rfl⟩
    · exact hμ.2.2.1 s ((cellDrop_bound hμ v x s).1.trans_lt hl)
    obtain ⟨hp,_,he,_⟩ := cellDrop_pos hμ ht
    have hv := hμ.2.2.1 t hp
    refine ⟨(erase_subset _ _).trans hv.1,fun i j hij hj => ?_⟩
    have hm := (mem_erase.mp hj).2
    refine mem_erase.mpr ⟨?_, hv.2 i j hij hm⟩
    rintro rfl
    exact he j hm hij
  · intro s hs t ht
    rcases eraseWeights_pos hs with hs | ⟨a,ha,rfl⟩ <;>
      rcases eraseWeights_pos ht with ht | ⟨b,hb,rfl⟩
    · exact hμ.2.2.2 s ((cellDrop_bound hμ v x s).1.trans_lt hs) t
        ((cellDrop_bound hμ v x t).1.trans_lt ht)
    · exact (erased_nested hμ hb hs).symm
    · exact erased_nested hμ ha ht
    · rcases hμ.2.2.2 a (cellDrop_pos hμ ha).1 b (cellDrop_pos hμ hb).1 with h | h
      · exact Or.inl (erase_subset_erase _ h)
      · exact Or.inr (erase_subset_erase _ h)

end
end Rigidity
