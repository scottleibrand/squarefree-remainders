import Rigidity.SharpBetaDeleteMarginal
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

theorem SharpSeries.inter (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (ha : lowerIdeal L A) (hna : A.Nonempty) (hn : n ≤ k-1) :
    lowerSurplus L (lowerPrefix τ n) p ≤ lowerSurplus L (A ∩ lowerPrefix τ n) p := by
  induction n with
  | zero => simp
  | succ n ih =>
    let j : Slot k := ⟨n,hn⟩
    let v := τ.symm j
    have hn' : n ≤ k-1 := by omega
    have he : lowerPrefix τ (n+1) = insert v (lowerPrefix τ n) := lowerPrefix_succ τ j
    have hu := lowerPrefix_ideal h.chronology n
    have hu' := lowerPrefix_ideal h.chronology (n+1)
    have hv : v ∉ lowerPrefix τ n := by simp [v,j]
    have hprev := ih hn'
    by_cases hm : v ∈ A
    · have eh : A ∩ lowerPrefix τ (n+1) = insert v (A ∩ lowerPrefix τ n) := by
        rw [he]; ext i; by_cases e : i = v <;> simp [e,hm]
      have hb := sharpInter ha hu'
      rw [eh] at hb
      have hs := sharpMarginal hk hc h.cone (sharpInter ha hu) hu inter_subset_right hv hb
      rw [eh,he]
      linarith
    have hb : n ≠ 0 := by
      intro hh
      rw [he,hh,lowerPrefix_zero] at hu'
      exact hm (sharpRoot_common ha hna hu')
    have e : A ∩ lowerPrefix τ (n+1) = A ∩ lowerPrefix τ n := by
      rw [he];ext i;by_cases e : i = v <;> simp [e,hm]
    rw [e,h.stage _ hn,ite_eq_right (Nat.succ_ne_zero _)]
    rw [h.stage _ hn',ite_eq_right hb] at hprev
    exact hprev

theorem SharpSeries.super (h : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L) :
    sharpSuper L p := by
  intro A ha hne
  have he := h.inter hk hc ha hne (le_refl (k-1))
  rw [h.stage _ le_rfl,ite_eq_right (by omega : k-1 ≠ 0),lowerPrefix_last,inter_univ] at he
  exact he


end
end Rigidity
