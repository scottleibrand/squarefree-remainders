import Rigidity.LowerOrderSeries
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

theorem lowerSurplus_price (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : lowerCone L p) (ha : lowerIdeal L A) (hv : v ∉ A)
    (hb : lowerIdeal L (insert v A)) (h : ∀ i ∈ A, p' i = p i)
    (hle : lowerSurplus L (insert v A) p' ≤ lowerSurplus L (insert v A) p) :
    p' v ≤ p v := by
  by_contra! ht
  linarith [lowerSurplus_progress hk hc hp ha hv hb h ht.le]

theorem LowerSeries.agree (hp : LowerSeries L τ p) (hk : 2 ≤ k) (hc : canonicalRows L)
    (hq : lowerCone L p') (hn : n ≤ k-1)
    (he : ∀ m ≤ n, lowerSurplus L (lowerPrefix τ m) p' = lowerGoal k m) :
    ∀ v ∈ lowerPrefix τ n, p' v = p v := by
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

theorem lowerSeries_minimum (hk : 2 ≤ k) (hc : canonicalRows L) :
    ∃ (τ : Equiv.Perm (Slot k)) (p : Prices k), LowerSeries L τ p ∧
      ∀ (σ : Equiv.Perm (Slot k)) (r : Prices k), LowerSeries L σ r → ∑ v, p v ≤ ∑ v, r v := by
  let S := univ.filter (lowerOrder L)
  have hs : S.Nonempty :=
    ⟨1,mem_filter.mpr ⟨mem_univ _,fun _ _ h => h.1⟩⟩
  have h (σ) (hσ : σ ∈ S) := lowerSeries_exists hk hc (mem_filter.mp hσ).2
  let f (σ : Equiv.Perm (Slot k)) := if hσ : σ ∈ S then (h σ hσ).choose else (0 : Prices k)
  have hf (σ) (hσ : σ ∈ S) : LowerSeries L σ (f σ) := by
    simp only [f,dite_eq_left hσ]
    exact (h σ hσ).choose_spec
  obtain ⟨τ,hτ,hmin⟩ := S.exists_min_image (fun σ => ∑ v, f σ v) hs
  refine ⟨τ,f τ,hf τ hτ,fun σ r hr => ?_⟩
  have hσ : σ ∈ S := mem_filter.mpr ⟨mem_univ _,hr.chronology⟩
  have he : f σ = r := by
    ext v
    exact hr.agree hk hc (hf σ hσ).cone le_rfl (hf σ hσ).stage v (by simp)
  exact (hmin σ hσ).trans_eq (by rw [he])

theorem lowerGoal_strict (hj : 0 < n) (hk : 2 ≤ k) :
    2 * lowerGoal k (n+1) < lowerGoal k n + lowerGoal k (n+2) := by
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simp only [lowerGoal,ite_eq_right hj.ne',Nat.succ_ne_zero,↓reduceIte,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  field_simp
  nlinarith


end
end Rigidity
