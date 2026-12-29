import Rigidity.LowerOrderSolve
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}


def lowerStage (τ : Equiv.Perm (Slot k)) (i : Slot k) :=
  lowerPrefix τ (i.val+1)

@[simp] theorem lowerStage_mem {i : Slot k} : v ∈ lowerStage τ i ↔ τ v ≤ i :=
  lowerPrefix_mem.trans Nat.lt_succ_iff

theorem lowerStage_strict (τ : Equiv.Perm (Slot k)) : StrictMono (lowerStage τ) := by
  intro i j h
  refine lt_of_le_not_ge (lowerPrefix_mono _ (Nat.succ_le_succ h.le)) ?_
  intro he
  have hh := he (show τ.symm j ∈ lowerStage τ j by simp)
  exact h.not_ge (by simpa using hh)

structure LowerTable (L : SplitRows k) (τ π : Equiv.Perm (Slot k)) (p : Prices k) where
  series : LowerSeries L τ p
  sorted : ∀ i j, p i < p j → π i < π j
  μ : Slot k → BitColumn k → ℝ
  law : ∀ i, μ i ∈ probVectors (BitColumn k)
  optimal : ∀ i, lowerPress L (lowerStage τ i) p = priceEval p (retainedScore L π (μ i) (lowerStage τ i))
  bound : ∀ i v, v ∈ lowerStage τ i → localScoreBounds L (lowerStage τ i) v
    (retainedScore L π (μ i) (lowerStage τ i) v)

theorem lowerTable_exists (hk : 2 ≤ k) (hc : canonicalRows L)
    (hp : LowerSeries L τ p) (hπ : ∀ i j, p i < p j → π i < π j) :
    Nonempty (LowerTable L τ π p) := by
  have ha (i) : lowerIdeal L (lowerStage τ i) := lowerPrefix_ideal hp.chronology _
  choose μ hμ hs hm hl using fun i => lowerOrderMax_proof hk hc hp.cone (ha i) hπ
  refine ⟨⟨hp,hπ,μ,hμ,hm,?_⟩⟩
  intro i v hv
  have ht := hp.cone.ord hπ
  have hw := hl i _ Subset.rfl (ha i)
  refine ⟨?_,?_,lower_pair_score hc hv (hμ i) ht hw⟩
  · intro hb
    obtain ⟨hl,hu,_⟩ := bottom_score ((ha i).full hk) hb hv (hμ i) (hw v hv)
    constructor <;> linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  intro hn
  unfold splitBottom at hn
  push Not at hn
  obtain ⟨w,hw',hd⟩ := hn
  have := internal_score hd.1 hw' hv (hμ i) ht hw
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

namespace LowerTable
variable (D : LowerTable L τ π p)
def M (i : Slot k) := lowerGradient L π (D.μ i) (lowerStage τ i)

theorem eval (i : Slot k) :
    priceEval p (D.M i) = lowerGoal k (i.val+1) := by
  rw [M,lowerGradient_value,←D.optimal]
  exact D.series.stage _ i.isLt

theorem triangular : LowerTriangular τ D.M := by
  refine ⟨fun i v h => ?_,fun i => ?_⟩
  · simp [M,lowerGradient,h.not_ge]
  have he : lowerStage τ i = insert (τ.symm i) (lowerPrefix τ i.val) := lowerPrefix_succ _ _
  have hb : splitBottom L (τ.symm i) (lowerStage τ i) := by
    rw [he]
    exact (lowerPrefix_ideal D.series.chronology _).bottom (by simp)
  have hw : τ.symm i ∈ lowerStage τ i := by simp
  have hh := ((D.bound _ _ hw).1 hb).1
  simp only [M,lowerGradient,hw,↓reduceIte]
  linarith

theorem inactive {i : Slot k} (h : τ v ≤ i) (hb : ¬ splitBottom L v (lowerStage τ i)) :
    D.M i v ≤ -1/10 := by
  have hv : v ∈ lowerStage τ i := lowerStage_mem.mpr h
  simp only [M,lowerGradient,hv,↓reduceIte]
  linarith [(D.bound _ _ hv).2.1 hb]

theorem positive {i : Slot k} (h : τ v ≤ i) (hb : splitBottom L v (lowerStage τ i)) :
    0 < D.M i v := by
  have hv : v ∈ lowerStage τ i := lowerStage_mem.mpr h
  simp only [M,lowerGradient,hv,↓reduceIte]
  linarith [((D.bound _ _ hv).1 hb).1]
end LowerTable


end
end Rigidity
