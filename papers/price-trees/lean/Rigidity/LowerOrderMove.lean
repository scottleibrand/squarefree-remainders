import Rigidity.LowerOrderSwap
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

variable {a b : Slot k}

theorem LowerSeries.move (hp : LowerSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hm : lowerSubmod) (h : a.val+1 = b.val)
    (hi : ¬splitAncestor L (τ.symm a) (τ.symm b)) :
    ∃ (σ : Equiv.Perm (Slot k)) (r : Prices k), LowerSeries L σ r ∧
      (∀ i ∈ lowerPrefix τ a.val, r i = p i) ∧ p (τ.symm a) < r (τ.symm a) ∧
      ∀ m ≤ k-1, m ≠ a.val+1 → lowerSurplus L (lowerPrefix τ m) r = lowerGoal k m := by
  obtain ⟨r,hr⟩ := lowerSeries_exists hk hc (hp.chronology.swap h hi)
  have he (m) (hm : m ≤ k-1) (he : m ≠ a.val+1) :
      lowerSurplus L (lowerPrefix τ m) r = lowerGoal k m := by
    rw [←lowerPrefix_swap h he,hr.stage _ hm]
  have hf := hp.agree hk hc hr.cone (Nat.le_of_lt a.isLt) fun m hm =>
    he m (hm.trans a.isLt.le) (by omega)
  refine ⟨_,r,hr,hf,?_,he⟩
  have ho := hp.chronology
  have hs := ho.swap h hi
  have hv : τ.symm a ∉ lowerPrefix τ a.val := by simp
  have hw : τ.symm b ∉ lowerPrefix τ a.val := by simp [← h]
  have hd : τ.symm a ≠ τ.symm b := τ.symm.injective.ne (by
    intro e;rw [e] at h;omega)
  have ha := lowerPrefix_ideal ho a.val
  have hb := lowerPrefix_ideal ho (a.val+1)
  have hc' := lowerPrefix_ideal hs (a.val+1)
  rw [lowerPrefix_succ] at hb
  rw [lowerPrefix_changed h] at hc'
  have hm' := lowerSurplus_submod hm hk hc hr.cone ha hd hv hw hb hc'
  rw [←lowerPrefix_joint h,←lowerPrefix_changed h,he _ a.isLt.le (by omega),
    he _ (by omega : a.val+2 ≤ k-1) (by omega),hr.stage _ a.isLt] at hm'
  have hgt : lowerSurplus L (insert (τ.symm a) (lowerPrefix τ a.val)) p <
      lowerSurplus L (insert (τ.symm a) (lowerPrefix τ a.val)) r := by
    rw [←lowerPrefix_succ,hp.stage _ a.isLt]
    rw [lowerPrefix_succ]
    linarith [lowerGoal_strict (lowerPrefix_pos ho h hi) hk]
  by_contra! hle
  exact hgt.not_ge (show lowerSurplus L (insert (τ.symm a) (lowerPrefix τ a.val)) r ≤
      lowerSurplus L (insert (τ.symm a) (lowerPrefix τ a.val)) p by
    linarith [lowerSurplus_progress hk hc hr.cone ha hv hb
      (fun j hj => (hf _ hj).symm) hle])


end
end Rigidity
