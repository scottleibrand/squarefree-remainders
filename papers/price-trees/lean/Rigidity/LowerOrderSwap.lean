import Rigidity.LowerOrderMinimum
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

variable {a b : Slot k}

theorem lowerOrder.swap (ho : lowerOrder L τ) (h : a.val+1 = b.val)
    (hi : ¬splitAncestor L (τ.symm a) (τ.symm b)) :
    lowerOrder L (τ.trans (Equiv.swap a b)) := by
  intro i j he
  have hh : (τ i).val < (τ j).val := ho _ _ he
  have hn : ¬(τ i = a ∧ τ j = b) := fun h => hi (by rw [←h.1,←h.2];simpa using he)
  simp only [Equiv.trans_apply,Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def,Fin.ext_iff] at * <;> omega

theorem lowerPrefix_swap (h : a.val+1 = b.val) (hn : n ≠ a.val+1) :
    lowerPrefix (τ.trans (Equiv.swap a b)) n = lowerPrefix τ n := by
  ext v
  simp only [lowerPrefix_mem,Equiv.trans_apply,Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff,ne_eq] at * <;> omega

theorem lowerPrefix_joint (h : a.val+1 = b.val) :
    lowerPrefix τ (a.val+2) = insert (τ.symm b) (insert (τ.symm a) (lowerPrefix τ a.val)) := by
  rw [show a.val+2 = b.val+1 by omega,lowerPrefix_succ,← h,lowerPrefix_succ]

theorem lowerPrefix_changed (h : a.val+1 = b.val) :
    lowerPrefix (τ.trans (Equiv.swap a b)) (a.val+1) =
      insert (τ.symm b) (lowerPrefix τ a.val) := by
  rw [lowerPrefix_succ,lowerPrefix_swap h (by omega)]
  simp

theorem lowerPrefix_pos (ho : lowerOrder L τ) (h : a.val+1 = b.val)
    (hi : ¬splitAncestor L (τ.symm a) (τ.symm b)) : 0 < a.val := by
  by_contra! h₀
  have he : a.val = 0 := by omega
  have aux (σ : Equiv.Perm (Slot k)) (hs : lowerOrder L σ) :
      (σ.symm a).val = 0 := by
    by_contra h'
    obtain ⟨w,hd⟩ := lowerOrder_parent (Nat.pos_of_ne_zero h') L
    have ht := hs _ _ hd.1
    rw [σ.apply_symm_apply] at ht
    have : (σ w).val < a.val := ht
    omega
  have h₁ := aux τ ho
  have h₂ := aux _ (ho.swap h hi)
  simp only [Equiv.symm_trans_apply,Equiv.symm_swap,Equiv.swap_apply_left] at h₂
  have hh := τ.symm.injective (Fin.ext (h₁.trans h₂.symm))
  rw [hh] at h; omega

theorem lowerSurplus_submod (hm : lowerSubmod) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hne : v ≠ w) (hv : v ∉ A) (hw : w ∉ A)
    (hb : lowerIdeal L (insert v A)) (hd : lowerIdeal L (insert w A)) :
    lowerSurplus L A p + lowerSurplus L (insert w (insert v A)) p ≤
      lowerSurplus L (insert v A) p + lowerSurplus L (insert w A) p := by
  have h := hm hk hc hp ha hne.symm hw hv hd hb
  have he : w ∉ insert v A := by simpa [hne.symm] using hw
  simp only [lowerSurplus,sum_insert he,sum_insert hv,sum_insert hw]
  linarith


end
end Rigidity
