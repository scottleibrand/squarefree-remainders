import Rigidity.LowerOrderTable
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

namespace LowerTable
variable (D : LowerTable L τ π p) {a : Prices k}
  {i j : Slot k}

theorem move_direct (h : i.val+1 = j.val)
    (ha : lowerEquation D.M a) (hi : a i < 0) (hj : ∀ u, i < u → 0 ≤ a u)
    (he : splitAncestor L (τ.symm i) (τ.symm j)) : False := by
  have ho := D.series.chronology
  have hd : directSplit L (τ.symm i) (τ.symm j) := by
    refine ⟨he,?_⟩
    rintro ⟨u,h₁,h₂⟩
    have h₃ := ho _ _ h₁
    have h₄ := ho _ _ h₂
    rw [τ.apply_symm_apply] at h₃ h₄
    simp only [Fin.lt_def] at h₃ h₄
    omega
  have hh : ∑ u, a u * D.M u (τ.symm i) ≤ 0 := by
    refine sum_nonpos fun u _ => ?_
    rcases lt_trichotomy u i with e|rfl|e
    · rw [D.triangular.zero u _ (by simpa using e),mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg hi.le (D.triangular.diag _).le
    have hm : τ.symm j ∈ lowerStage τ u := by
      simp only [lowerStage_mem,Equiv.apply_symm_apply,Fin.le_def]
      have : i.val < u.val := e
      omega
    exact mul_nonpos_of_nonneg_of_nonpos (hj u e)
      ((D.inactive (by simpa using e.le) (fun hb => hb _ hm hd)).trans (by norm_num))
  rw [ha] at hh
  linarith

theorem move_early (hf : ∀ v ∈ lowerPrefix τ i.val, p' v = p v)
    {u : Slot k} (hu : u < i) : priceEval p' (D.M u) = priceEval p (D.M u) := by
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ lowerPrefix τ i.val
  · rw [hf _ h]
  have he : i ≤ τ v := le_of_not_gt (fun e => h (lowerPrefix_mem.mpr e))
  rw [D.triangular.zero _ _ (hu.trans_le he),mul_zero,mul_zero]

theorem move_pivot (hf : ∀ v ∈ lowerPrefix τ i.val, p' v = p v)
    (hv : p (τ.symm i) < p' (τ.symm i)) :
    priceEval p (D.M i) < priceEval p' (D.M i) := by
  rw [← sub_pos,priceEval,priceEval,←sum_sub_distrib,sum_eq_single (τ.symm i)]
  · rw [←sub_mul]
    exact mul_pos (sub_pos.mpr hv) (D.triangular.diag i)
  · intro v _ hn
    rcases lt_or_gt_of_ne (show τ v ≠ i by
      intro e; exact hn (by rw [←e,τ.symm_apply_apply])) with h|h
    · rw [hf _ (lowerPrefix_mem.mpr h),sub_self]
    rw [D.triangular.zero _ _ h,mul_zero,mul_zero,sub_self]
  simp

theorem nonnegative (hk : 2 ≤ k) (hc : canonicalRows L) (hm : lowerSubmod)
    (hmin : ∀ (σ : Equiv.Perm (Slot k)) (r : Prices k), LowerSeries L σ r →
      ∑ v, p v ≤ ∑ v, r v) (ha : lowerEquation D.M a) : ∀ i, 0 ≤ a i := by
  by_contra! hh
  let S := univ.filter (fun i => a i < 0)
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.max' hs
  have hi : a i < 0 := (mem_filter.mp (S.max'_mem hs)).2
  have hl (u) (hu : i < u) : 0 ≤ a u :=
    le_of_not_gt (fun e => hu.not_ge (S.le_max' u (mem_filter.mpr ⟨mem_univ _,e⟩)))
  have hnext : i.val+1 < k-1 := by
    by_contra! he
    exact hi.not_ge (D.triangular.last ha i (fun j => show j.val ≤ i.val by omega)).le
  let j : Slot k := ⟨i.val+1,hnext⟩
  have hj : i.val+1 = j.val := rfl
  obtain ⟨σ,r,hr,hf,hv,he⟩ := D.series.move hk hc hm hj (D.move_direct hj ha hi hl)
  have ht : ∑ u, a u * priceEval r (D.M u) < ∑ u, a u * priceEval p (D.M u) := by
    have h₀ := mul_lt_mul_of_neg_left (D.move_pivot hf hv) hi
    refine sum_lt_sum (fun u _ => ?_) ⟨i,mem_univ _,h₀⟩
    rcases lt_trichotomy u i with e|e|e
    · exact le_of_eq (congrArg _ (D.move_early hf e))
    · subst u; exact h₀.le
    apply mul_le_mul_of_nonneg_left _ (hl u e)
    rw [D.eval,←he (u.val+1) u.isLt (by
      have : i.val < u.val := e
      omega)]
    exact lowerGradient_le (D.law u)
  rw [ha.eval,ha.eval] at ht
  exact ht.not_ge (hmin _ _ hr)

end LowerTable

end
end Rigidity
