import Rigidity.ExchSubBoxes
import Rigidity.LowerOrderPressure

/-! Eliminating the first remaining split. The same law suffices for the
upper Bellman inequality. Re-randomizing that split gives the reverse
inequality with matching history, including zero-mass fibres. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {μ : BitColumn k → ℝ} {v w : Slot k}
variable {c d e f : Prices k} {P Q U : SplitSet k} {a b t i j : ℕ} {r s l : ℝ}
variable {u : Slot k} {x y : BitColumn k}

variable {ν : BitColumn k → ℝ} {T : SplitSet k}

def exchSubValue (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A B : SplitSet k) (c : Prices k) (μ : BitColumn k → ℝ) :=
  priceEval p (retainedScore L τ μ B) + ∑ x, μ x * exchPot L p A B c x

def exchRemainder (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A B : SplitSet k) (c : Prices k) (v : Slot k) (μ : BitColumn k → ℝ) :=
  priceEval p (retainedScore L τ μ (B.erase v)) +
    ∑ x, μ x * (exchPot L p A (B.erase v) (exchUpdate L p v c) x -
        p v * exchBranchPay L B v (exchTilt L p B c v) x)

def exchPrefix (τ : Equiv.Perm (Slot k)) (T : SplitSet k) :=
  ∀ i j, τ i < τ j → j ∈ T → i ∈ T

structure exchState (L : SplitRows k) (p : Prices k) (τ : Equiv.Perm (Slot k))
    (A T : SplitSet k) (c : Prices k) : Prop where
  supp : ∀ i ∉ T, c i = 0
  upper : ∀ μ ∈ probVectors (BitColumn k), exchSubValue L p τ A (A \ T) c μ ≤ lowerPress L A p
  witness : ∃ μ ∈ probVectors (BitColumn k), lowerPress L A p ≤ exchSubValue L p τ A (A \ T) c μ

theorem exchEval_restrict :
    priceEval p (retainedScore L τ μ B) = ∑ i ∈ B, p i * retainedScore L τ μ B i := by
  symm
  exact sum_subset (subset_univ _) (fun i _ hi => by simp [retainedScore,hi])

theorem exchEval_step (hv : v ∈ B)
    (he : ∀ u ∈ B.erase v, retainedScore L τ ν B u = retainedScore L τ μ (B.erase v) u) :
    priceEval p (retainedScore L τ ν B) =
      priceEval p (retainedScore L τ μ (B.erase v)) + p v * retainedScore L τ ν B v := by
  rw [exchEval_restrict,exchEval_restrict,←sum_erase_add _ _ hv]
  exact congrArg (· + _) (sum_congr rfl fun i hi => by rw [he i hi])

theorem exchEval_same (hτ : ∀ i ∈ B, τ v ≤ τ i) (u : Slot k) (hu : u ∈ B.erase v) :
    retainedScore L τ μ B u = retainedScore L τ μ (B.erase v) u := by
  have eq : keptHistory L τ B u = keptHistory L τ (B.erase v) u := by
    funext x y
    exact propext ⟨fun g i hi => g _ (mem_of_mem_erase hi),
      fun g i hi he => g i (mem_erase.mpr ⟨fun e => he.not_ge (e.symm ▸ hτ _ (mem_of_mem_erase hu)),hi⟩) he⟩
  simp only [retainedScore,mem_of_mem_erase hu,hu,↓reduceIte]
  exact congrArg (fun F => partitionEntropy μ
    (fun x y => splitLetter L u x = splitLetter L u y ∧ F x y) - partitionEntropy μ F) eq

theorem exchValue_before (hc : canonicalRows L) (h : exchSubStage L A B v)
    (hp : 0 < p v) (hz : c v = 0)
    (hg : ∀ g : BitColumn k → ℝ, (∀ x y, pressLetters L (B.erase v) x y → g x = g y) →
        ∑ x, ν x * g x = ∑ x, μ x * g x)
    (he : ∀ u ∈ B.erase v, retainedScore L τ ν B u = retainedScore L τ μ (B.erase v) u) :
    exchSubValue L p τ A B c ν = exchRemainder L p τ A B c v μ + p v *
      (retainedScore L τ ν B v +
        ∑ x, ν x * (if exchMerge L B v x then exchTilt L p B c v x else 0)) := by
  have e := hg (fun x => exchPot L p A (B.erase v) (exchUpdate L p v c) x -
      p v * exchBranchPay L B v (exchTilt L p B c v) x)
    (fun _ _ g => by rw [exchPot_congr g,exchPay_congr g (exchTilt_congr g)])
  unfold exchSubValue exchRemainder
  rw [exchEval_step h.mem he,←e]
  simp only [exchPot_step hc h hp hz,mul_add,sum_add_distrib,mul_sum]
  ring_nf

theorem exchValue_after :
    exchSubValue L p τ A (B.erase v) (exchUpdate L p v c) μ =
      exchRemainder L p τ A B c v μ + p v *
        ∑ x, μ x * exchBranchPay L B v (exchTilt L p B c v) x := by
  unfold exchSubValue exchRemainder
  simp only [mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (p v)]
  ring

theorem exchValue_step (hb : exchOneStep) (hk : 2 ≤ k) (hc : canonicalRows L)
    (ho : ∀ i j, splitAncestor L i j → τ i < τ j)
    (h : exchSubStage L A B v) (hg : ∀ i ∈ B, ∀ j ∈ A, τ i < τ j → j ∈ B)
    (hτ : ∀ i ∈ B, τ v ≤ τ i) (hp : 0 < p v) (hz : c v = 0)
    (hμ : μ ∈ probVectors (BitColumn k)) :
    exchSubValue L p τ A B c μ ≤ exchSubValue L p τ A (B.erase v) (exchUpdate L p v c) μ ∧
    ∃ ν ∈ probVectors (BitColumn k),
      exchSubValue L p τ A (B.erase v) (exchUpdate L p v c) μ = exchSubValue L p τ A B c ν := by
  obtain ⟨le,ν,hν,eg,eh,eq⟩ := hb hk hc ho h.ideal h.sub hg h.mem hτ
    (exchTilt L p B c v) (fun _ _ g => exchTilt_congr g) μ hμ
  rw [exchValue_after]
  constructor
  · rw [exchValue_before (μ := μ) hc h hp hz (fun _ _ => rfl) (exchEval_same hτ)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le hp.le)
  exact ⟨ν,hν,by rw [exchValue_before hc h hp hz eg eh,eq]⟩

end
end Rigidity
