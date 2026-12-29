import Rigidity.LowerQuantSiblings
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k r : ℕ}

variable {L : SplitRows k} {A : SplitSet k} {v u w : Slot k} {τ : Equiv.Perm (Slot k)}
    {q : BitColumn k → ℝ}

theorem lower_joint_point {f g a b : Prop} {m : Fin 3 → ℝ} (h : branchLaw f g m)
    (ha : f → a) (hb : g → b) :
    reverseEntropy m ≤ 9/10000 + 4054/10000 * (freeCount a + freeCount b) +
      287/1000 * (freeCount b + (1-freeCount b)*freeCount a) := by
  have he := h.bounds.1
  by_cases hf : f <;> by_cases hg : g
  · simp only [freeCount,hf,hg,ha hf,hb hg,↓reduceIte] at he ⊢
    linarith [log_three_lt_d9]
  · by_cases hl : b <;> simp only [freeCount,hf,hg,ha hf,hl,↓reduceIte] at he ⊢ <;>
      linarith [log_two_lt_d9]
  · by_cases hl : a <;> simp only [freeCount,hf,hg,hb hg,hl,↓reduceIte] at he ⊢ <;>
      linarith [log_two_lt_d9]
  rw [lower_score_forced h hf hg]
  by_cases hl : a <;> by_cases hr : b <;> norm_num [freeCount,hl,hr]

theorem lower_joint_idle (hq : q ∈ probVectors (BitColumn k))
    (ht : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ j ∈ A, ∀ x, 0 < q x → branchLaw (childFree L A j false x)
      (childFree L A j true x) (retainedAtoms L τ q A j x))
    (ha : u ∈ A) (hb : w ∈ A) (he : τ u < τ w) :
    (∑ x, q x * (9/10000 +
      4054/10000 * (freeCount (lowerIdle L A u x) + freeCount (lowerIdle L A w x)) +
      287/1000 * (freeCount (lowerIdle L A w x) +
        (1-freeCount (lowerIdle L A w x))*freeCount (lowerIdle L A u x)))) ≤
      6216/10000 := by
  have hi (v) (hv : v ∈ A) :
      ∑ x, q x * freeCount (lowerIdle L A v x) ≤ 1/2 := by
    simpa only [one_mul,mul_one,hq.2] using lower_idle_split hq ht (hl v hv)
      (g := fun _ => (1:ℝ)) (fun _ => zero_le_one) (fun _ _ _ => rfl)
  have hj := lower_idle_split hq ht (hl u ha)
    (g := fun x => 1-freeCount (lowerIdle L A w x))
    (fun x => by unfold freeCount; split <;> norm_num)
    (fun _ _ h => by rw [lower_idle_kept ht he hb h])
  simp only [mul_sub,mul_one,sum_sub_distrib,hq.2] at hj
  simp only [mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (q _) (4054/10000),mul_left_comm (q _) (287/1000)]
  simp only [← Finset.mul_sum,← sum_mul]
  linarith [hq.2,hi u ha,hi w hb]


end
end Rigidity
