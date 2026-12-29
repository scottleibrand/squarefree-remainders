import Rigidity.CreditInputs
import Rigidity.FlagCredits
import Rigidity.Counterexample

/-! Plug the finite pivot accounting lemma into the actual strict flag test. -/
namespace Rigidity
open Filter Finset
open scoped Classical Topology

theorem coordinateTests_strict {k r : ℕ} {F : EntropyFlag k r} {b : ℝ}
    (hc : coordinateTests F b) : fullStrictEntropy F b := by
  obtain ⟨hb,hl,hf,hv,a,h,hpos,ht⟩ := hc
  refine ⟨⟨hb,hl,?_⟩,hf,hv⟩
  intro W hw hd
  obtain ⟨m,hm,hm',hdim,hchain⟩ := ht W hw
  have hp : ∃ i j, m i j := by
    obtain ⟨j,hj⟩ := hd
    rw [← hdim j] at hj
    by_contra! hn
    simp [hn] at hj
  have hz (j : Fin (r+1)) : 0 ≤ stageLength F b j := by
    unfold stageLength
    split
    · exact sub_nonneg.mpr (F.descending (Fin.lt_def.mpr (Nat.lt_succ_self _))).le
    · exact sub_nonneg.mpr (hl.le.trans (F.descending.antitone (Fin.le_last j)))
  have hu := flagSurplus a m hm hm' hp (stageLength F b) (reserve b)
    (cosetEntropy F W) h hz hchain hpos
  simp_rw [hdim] at hu
  have he (j : Fin (r+1)) :
      stageLength F b j * cosetEntropy F W j -
      (stageLength F b j + reserve b j) * rankCost F W j =
      stageLength F b j * (cosetEntropy F W j - rankCost F W j) -
        reserve b j * rankCost F W j := by ring
  simp_rw [he] at hu
  rw [sum_sub_distrib] at hu
  simpa [entropySurplus, reserve, ite_mul] using sub_pos.mp hu

theorem cutFlags_of_credits (h : cutCredits) : cutFlags := by
  intro B T hc
  obtain ⟨r,F,ht⟩ := h B T hc
  exact ⟨r,F,coordinateTests_strict ht⟩

theorem logProb_split (D : ℝ) (E G : Finset ℕ → Prop) :
    logProb D E = logProb D (fun A => E A ∧ G A) +
      logProb D (fun A => E A ∧ ¬ G A) := by
  unfold logProb
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro A _
  by_cases he : E A <;> by_cases hg : G A <;> simp [he,hg]

theorem logProb_complement (D : ℝ) (E : Finset ℕ → Prop) :
    logProb D (fun A => ¬ E A) = 1 - logProb D E := by
  have he := logProb_split D (fun _ => True) E
  have ht : logProb D (fun _ => True) = 1 := by simp [logProb,atomWeight_total]
  rw [ht] at he
  simp only [true_and] at he
  linarith

theorem rescue_step {D δ ρ : ℝ} (hr : 0 ≤ ρ) {E F G : Finset ℕ → Prop}
    (hsub : ∀ A, F A → E A) (hbad : logProb D (fun A => ¬ G A) ≤ δ)
    (hs : ρ * logProb D (fun A => E A ∧ G A) ≤
      logProb D (fun A => E A ∧ ¬ F A)) :
    logProb D F ≤ (1-ρ) * logProb D E + ρ * δ := by
  have hx := logProb_mono (D := D) (E := fun A => E A ∧ ¬ G A)
    (F := fun A => ¬ G A) (fun _ _ h => h.2)
  have he : logProb D E - δ ≤ logProb D (fun A => E A ∧ G A) := by
    linarith [logProb_split D E G]
  have hf : F = (fun A => E A ∧ F A) := by
    ext A
    exact ⟨fun h => ⟨hsub A h,h⟩, And.right⟩
  have hf' := logProb_split D E F
  rw [← hf] at hf'
  linarith [mul_le_mul_of_nonneg_left he hr]

theorem rescue_tendsto {k : ℕ} {b : ℝ} (h : finiteRescue k b) :
    Tendsto (fun D : ℝ => logProb D (treeEvent k b D)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    let δ := (1-x)/2
    have hd : 0 < δ := by unfold δ; linarith
    obtain ⟨ρ,hr,hu,hsteps⟩ := h δ hd
    have hr' : 0 ≤ 1 - ρ := by linarith
    obtain ⟨J,hJ⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr'
      (by linarith)).eventually (gt_mem_nhds hd)).exists
    filter_upwards [hsteps J] with D hD
    obtain ⟨S,hmono,hstep⟩ := hD
    have hj (j : ℕ) (hj : j ≤ J) :
        logProb D (miss k b D (S j)) ≤ (1-ρ)^j + δ := by
      induction j with
      | zero =>
        rw [pow_zero]
        linarith [logProb_le_one D (miss k b D (S 0))]
      | succ j ih =>
        obtain ⟨G,hg,hs⟩ := hstep j hj
        have inc (A : Finset ℕ) :
            miss k b D (S (j+1)) A → miss k b D (S j) A := by
          intro hn he
          apply hn
          refine equalSums_mono le_rfl ?_ he
          intro i hi
          obtain ⟨hi',hgt⟩ := mem_filter.mp hi
          obtain ⟨ha,hmem⟩ := mem_inter.mp hi'
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨ha,hmono (Nat.le_succ j) hmem⟩,hgt⟩
        apply le_trans (rescue_step hr.le inc hg hs)
        rw [pow_succ]
        linarith [mul_le_mul_of_nonneg_left (ih (by omega)) hr']
    have hh : logProb D (fun A => ¬ treeEvent k b D A) ≤
        logProb D (miss k b D (S J)) := by
      refine logProb_mono fun A _ hn he => hn (equalSums_mono le_rfl ?_ he)
      intro i hi
      obtain ⟨hi',hgt⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_inter.mp hi').1,hgt⟩
    rw [logProb_complement] at hh
    change (1 - ρ)^J < δ at hJ
    have eq : 2*δ = 1-x := by unfold δ; ring
    linarith [hj J le_rfl]
  · exact fun _ hx => Eventually.of_forall fun D => (logProb_le_one D _).trans_lt hx

theorem cuts_of_rescue (laws : cutCredits) (rescue : rescueFromCredits) :
    cutRealization := by
  intro B T hc
  obtain ⟨r,F,ht⟩ := laws B T hc
  have hk : 2 ≤ leafCount T := by
    have hp (t : BinaryTree) : 1 ≤ leafCount t := by
      induction t with
      | leaf => exact le_rfl
      | fork l r hl hr => rw [leafCount]; omega
    cases T with
    | leaf => exact False.elim (hc.2.2.not_ge hc.2.1)
    | fork l r => simpa only [leafCount] using Nat.add_le_add (hp l) (hp r)
  exact ⟨ht.1, ht.2.1.trans_le ((F.timeRange _).2),rescue_tendsto (rescue _ hk r F _ ht)⟩

theorem not_conjectureOne_of_rescue (laws : cutCredits) (rescue : rescueFromCredits) :
    ¬ conjectureOne := not_conjectureOne_of_cuts (cuts_of_rescue laws rescue)

end Rigidity

namespace Rigidity

/-- Coordinate route through the general strict-flag transfer.
Here the earlier pivot accounting theorem is actually in the proof term. -/
theorem not_conjectureOne_of_credits (laws : cutCredits) (transfer : fullStrictTransfer) :
    ¬ conjectureOne :=
  not_conjectureOne_of_flags (cutFlags_of_credits laws) transfer

end Rigidity
