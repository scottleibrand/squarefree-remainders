import Rigidity.LowerOrderSupport
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {n j : ℕ} {τ σ : Equiv.Perm (Slot k)} {p' : Prices k}

variable {r : ℕ} {a : Prices k}

namespace LowerSupport
variable (F : LowerSupport a r) (D : LowerTable L τ π p)

theorem pays (hk : 2 ≤ k) (ha : lowerEquation D.M a)
    (v : Slot k) (I : Fin (r+1) → Prop)
    (hI : ∀ i j, i ≤ j → I j → I i)
    (hex : ∃ i, v ∈ lowerStage τ (F.idx i) ∧ I i) :
    (if v ∈ lowerStage τ (F.idx (Fin.last r)) ∧ I (Fin.last r) then beta k/20 else 0) <
      ∑ i, if v ∈ lowerStage τ (F.idx i) ∧ I i then
        F.weight i * (retainedScore L π (D.μ (F.idx i)) (lowerStage τ (F.idx i)) v - 1)
      else 0 := by
  have hb := (beta_regular hk).1
  by_cases h : ∀ i, I i
  · simpa [LowerTable.M,lowerGradient,h,F.complete, mul_ite] using
      (show beta k / 20 < ∑ i, F.weight i * D.M (F.idx i) v by
        rw [F.contribution D ha];linarith)
  have hl : ¬I (Fin.last r) := fun e => h fun j => hI _ _ (Fin.le_last j) e
  rw [ite_eq_right (fun e => hl e.2)]
  by_cases he : ∀ i, I i → splitBottom L v (lowerStage τ (F.idx i))
  · have hw (i) (hv : v ∈ lowerStage τ (F.idx i)) (hi : I i) :=
      mul_pos (F.weight_pos hk i) (sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1:ℝ)<1039/1000)
        (((D.bound _ _ hv).1 (he i hi)).1)))
    obtain ⟨i,hv,hi⟩ := hex
    refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
    · split
      next e => exact (hw _ e.1 e.2).le
      exact le_rfl
    rw [ite_eq_left ⟨hv,hi⟩]
    exact hw i hv hi
  push Not at he
  obtain ⟨i,hi,hnb⟩ := he
  unfold splitBottom at hnb
  push Not at hnb
  obtain ⟨u,hu,hd⟩ := hnb
  apply lt_of_lt_of_le (show 0 < ∑ j, F.weight j * D.M (F.idx j) v by
    rw [F.contribution D ha];positivity)
  refine sum_le_sum fun j _ => ?_
  by_cases hj : I j
  · simp [LowerTable.M,lowerGradient,hj,mul_ite]
  have hij : i ≤ j := le_of_not_gt (fun h => hj (hI j i h.le hi))
  have hw : u ∈ lowerStage τ (F.idx j) :=
    (lowerStage_strict τ).monotone (F.idx.monotone hij) hu
  have hv : v ∈ lowerStage τ (F.idx j) :=
    lowerPrefix_ideal D.series.chronology _ v u hd.1 hw
  rw [ite_eq_right (fun e => hj e.2)]
  exact mul_nonpos_of_nonneg_of_nonpos (F.weight_pos hk _).le
    ((D.inactive (lowerStage_mem.mp hv) (fun h => h _ hw hd)).trans (by norm_num))

def plan (hk : 2 ≤ k) (hc : canonicalRows L) (ha : lowerEquation D.M a)
    (hm : beta k * ∑ i, a i ≤ 5/2) : LowerPlan k r where
  L := L
  A i := lowerStage τ (F.idx i)
  p := p
  price i j h := by linarith [D.series.cone.1 i,D.series.cone.2 i j h]
  grows := ((lowerStage_strict τ).comp F.idx.strictMono).monotone
  w := F.weight
  hw i := (F.weight_pos hk i).le
  b := beta k/20
  q i := orbitLaw L (lowerStage τ (F.idx i)) π (D.μ (F.idx i))
  g i := retainedScore L π (D.μ (F.idx i)) (lowerStage τ (F.idx i))
  hq i := lowerOrder_grade hk hc D.series.cone (lowerPrefix_ideal D.series.chronology _)
    D.sorted (D.law _)
  pays := F.pays D hk ha
  canonical := hc
  stages := (lowerStage_strict τ).comp F.idx.strictMono
  complete := F.complete τ
  positive := F.weight_pos hk
  total := F.allWeight hm
  boundary := div_pos (beta_regular hk).1 (by norm_num)
  closes i v w h := lowerPrefix_ideal D.series.chronology _ v w h.1
  localBound i := D.bound _

theorem fixed (hk : 2 ≤ k) (hc : canonicalRows L) (ha : lowerEquation D.M a)
    (hm : beta k * ∑ i, a i ≤ 5/2) :
    LowerFixed (F.plan D hk hc ha hm) π :=
  ⟨D.series.cone.ord D.sorted,D.sorted,D.series.cone.1,D.series.cone.2,
    fun i j h => D.series.edge i j h (by simp),
    fun i v hv => lowerOrder_single hk hc D.series.cone
      (lowerPrefix_ideal D.series.chronology _) D.sorted (D.law _) hv⟩

end LowerSupport

end
end Rigidity
