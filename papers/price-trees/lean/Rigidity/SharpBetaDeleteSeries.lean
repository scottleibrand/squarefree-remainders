import Rigidity.SharpBetaDeleteRoot
import Rigidity.LowerOrderMinimum
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p q b g : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {v w : Slot k} {n : ℕ}

structure SharpPartial (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (p : Prices k) (n : ℕ) : Prop where
  cone : lowerCone L p
  base : ∀ i ∈ lowerPrefix τ n, 1 ≤ p i
  edge : ∀ i j, directSplit L i j → j ∈ lowerPrefix τ n → p j ≤ 50*p i
  stage : ∀ m ≤ n, lowerSurplus L (lowerPrefix τ m) p = if m = 0 then 0 else 1

theorem sharpPartial_exists (hk : 2 ≤ k) (hc : canonicalRows L)
    (ho : lowerOrder L τ) (hn : n ≤ k-1) :
    ∃ p, SharpPartial L τ p n := by
  induction n with
  | zero =>
    obtain ⟨p,hp,hp'⟩ := cone_positive L hk
    refine ⟨p,⟨hp',hp.2⟩,by simp,by simp,?_⟩
    intro m hm
    simp [show m = 0 by omega,lowerSurplus_empty]
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih (by omega)
    let i : Slot k := ⟨n,hn⟩
    let v := τ.symm i
    have he : lowerPrefix τ (n+1) = insert v (lowerPrefix τ n) := lowerPrefix_succ τ i
    have hv : v ∉ lowerPrefix τ n := by simp [v,i]
    have hb := lowerPrefix_ideal ho (n+1)
    rw [he] at hb
    have hs := hp.stage n le_rfl
    have ha := lowerPrefix_ideal ho n
    obtain ⟨r,hr,hf,hrv,hu,hnew⟩ := sharpRoot hk hc hp.cone ha hv hb
      (by rw [lowerPrefix_card (by omega : n ≤ k-1)];exact hs) hp.base
    refine ⟨r,hr,?_,?_,?_⟩
    · intro j hj
      rw [he] at hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hrv
      rw [hf _ hj];exact hp.base _ hj
    · intro j u hd hu'
      rw [he] at hu'
      rcases mem_insert.mp hu' with rfl|hu'
      · exact hu _ hd
      rw [hf _ hu',hf j (ha _ _ hd.1 hu')]
      exact hp.edge _ _ hd hu'
    intro m hm
    rcases hm.eq_or_lt with rfl|hm
    · rw [he,hnew,ite_eq_right (Nat.succ_ne_zero _)]
    have hm' : m ≤ n := by omega
    exact (lowerSurplus_congr (fun j hj => hf _ (lowerPrefix_mono τ hm' hj))).trans
      (hp.stage m hm')


theorem sharpSeries_exists (hk : 2 ≤ k) (hc : canonicalRows L) (ho : lowerOrder L τ) :
    ∃ p, SharpSeries L τ p := by
  obtain ⟨p,hp⟩ := sharpPartial_exists hk hc ho le_rfl
  exact ⟨p,hp.cone,fun i => hp.base i (by simp),
    fun i j h => hp.edge i j h (by simp),hp.stage,ho⟩

theorem SharpSeries.agree (hp : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hq : lowerCone L q) (hn : n ≤ k-1)
    (he : ∀ m ≤ n, lowerSurplus L (lowerPrefix τ m) q = if m = 0 then 0 else 1) :
    ∀ v ∈ lowerPrefix τ n, q v = p v := by
  induction n with
  | zero => simp
  | succ n ih =>
    let i : Slot k := ⟨n,hn⟩
    have h : lowerPrefix τ (n+1) = insert (τ.symm i) (lowerPrefix τ n) := lowerPrefix_succ τ i
    have hh := ih (by omega) (fun m hm => he m (by omega))
    intro v hv
    rw [h] at hv
    rcases mem_insert.mp hv with rfl|hv
    · have ha := lowerPrefix_ideal hp.chronology n
      have hb := lowerPrefix_ideal hp.chronology (n+1)
      have hd : τ.symm i ∉ lowerPrefix τ n := by simp [i]
      have hh' := (he (n+1) le_rfl).trans (hp.stage _ hn).symm
      rw [h] at hb hh'
      exact le_antisymm (lowerSurplus_price hk hc hp.cone ha hd hb hh hh'.le)
        (lowerSurplus_price hk hc hq ha hd hb (fun j hj => (hh _ hj).symm) hh'.ge)
    exact hh _ hv


theorem SharpSeries.unique (hp : SharpSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hq : SharpSeries L τ q) : q = p := by
  funext i
  exact hp.agree hk hc hq.cone le_rfl hq.stage i (by simp)

end
end Rigidity
