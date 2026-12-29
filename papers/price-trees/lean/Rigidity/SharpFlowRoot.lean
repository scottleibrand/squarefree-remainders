import Rigidity.SharpMoveInputs
namespace Rigidity
open Real Finset SharpBeta
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {τ : Equiv.Perm (Slot k)}
  {v w u i j : Slot k}


theorem sharp_root_child (hk : 4 ≤ k) (hv : v.val = 0)
    (hd : directSplit L v w) (hb : w ∈ bottomSet L) :
    ∃ i, directSplit L v i ∧ i ≠ w := by
  let x : Slot k := ⟨1,by omega⟩
  let y : Slot k := ⟨2,by omega⟩
  have hx : directSplit L v x := by
    refine ⟨⟨show v.val < 1 by omega,?_⟩,?_⟩
    · intro j hj
      exact False.elim ((show j.val < v.val from hj).not_ge (by omega))
    rintro ⟨i,h₁,h₂⟩
    have e : v.val < i.val := h₁.1
    have f : i.val < 1 := h₂.1
    omega
  by_cases e : x = w
  · subst w
    refine ⟨y,⟨⟨show v.val < 2 by omega,?_⟩,?_⟩,by simp [x,y]⟩
    · intro j hj
      exact False.elim ((show j.val < v.val from hj).not_ge (by omega))
    rintro ⟨i,h₁,h₂⟩
    have he : i = x := Fin.ext (show i.val = 1 by
      have a : v.val < i.val := h₁.1
      have b : i.val < 2 := h₂.1
      omega)
    subst i
    exact ancestor_not_bottom h₂ hb
  exact ⟨x,hx,e⟩

theorem SharpSeries.root_credit (H : SharpSeries L τ p) (hk : 2 ≤ k)
    (hc : canonicalRows L) (hv : v.val = 0) :
    1 ≤ (log 3 - 1) * p v := by
  have hτ : (τ v).val = 0 := by
    let x : Slot k := ⟨0,by omega⟩
    by_contra hh
    have hx : 0 < (τ.symm x).val := by
      by_contra! h
      have g : v = τ.symm x := Fin.ext (by omega)
      rw [g,Equiv.apply_symm_apply] at hh
      exact hh rfl
    have ha := H.chronology v (τ.symm x) ⟨by simpa only [Fin.lt_def,hv],by
      intro j hj
      exact False.elim ((show j.val < v.val from hj).not_ge (by omega))⟩
    rw [Equiv.apply_symm_apply] at ha
    exact Nat.not_lt_zero _ ha
  have he : lowerPrefix τ 1 = {v} := by
    ext i
    rw [lowerPrefix_mem,mem_singleton]
    constructor
    · intro h
      exact τ.injective (Fin.ext (by omega))
    rintro rfl
    omega
  have ha : lowerIdeal L {v} := he ▸ lowerPrefix_ideal H.chronology 1
  have hh := H.stage 1 (by omega)
  rw [he,ite_eq_right (by decide : (1:ℕ) ≠ 0)] at hh
  obtain ⟨σ,hσ⟩ := H.cone.sorted
  obtain ⟨q,hq,_,h,hl⟩ := lowerOrderMax_proof hk hc H.cone ha hσ
  have hb : splitBottom L v {v} := by
    intro j hj h
    obtain rfl := mem_singleton.mp hj
    exact lt_irrefl _ h.1.1
  have hu := (bottom_score (ha.full hk) hb (mem_singleton_self _) hq
    (hl _ Subset.rfl ha _ (mem_singleton_self _))).2.1
  rw [lowerSurplus,h,←lowerGradient_value,priceEval,sum_eq_single v] at hh
  · simp [lowerGradient] at hh
    linarith [mul_le_mul_of_nonneg_left hu (H.cone.1 v).le]
  · intro j _ hj; simp [lowerGradient,hj]
  simp

theorem sharp_J_id : sharpJ * ratio = ratio + sharpJ := by
  unfold sharpJ
  have h : ratio - 1 ≠ 0 := by linarith [ratio_lower]
  field_simp
  ring

theorem sharp_J_lb : 3/2 ≤ sharpJ := by
  rw [sharpJ,le_div_iff₀ (by linarith [ratio_lower])]
  linarith [sharp_ratio_bounds.2]

end
end Rigidity
