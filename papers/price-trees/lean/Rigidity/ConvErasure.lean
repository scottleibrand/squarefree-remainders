import Rigidity.BottomErase
import Rigidity.ConvMixture
import Rigidity.ConvDelay

/-! From local branch probabilities to the mixed erasure theorem.
The edge gain is applied to a conditional mass before taking mixtures. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {i : Fin k}

theorem splitErasure_of_branches (e : optimalBranches k) : splitErasure k := by
  intro L hc p hp hpos g hg
  have he (i : Fin k) (τ : Equiv.Perm (Slot k)) (hs : ∀ v w, p v < p w → τ v < τ w)
      (q) (hq : q ∈ splitLaws L i.val)
      (hm : priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p) :
      stageErasure L i (retainedScore L τ q) := by
    have hτ (a b) (hab : splitAncestor L a b) : τ a < τ b :=
      hs a b (by linarith [hpos a,hp.2 a b hab])
    have hl := e L hc p hp hpos i τ hs q hq hm
    intro A ha v hv
    constructor
    · intro hb
      obtain ⟨lo,hi,hz⟩ := bottom_score ha hb hv hq.1 (hl A ha v hv)
      refine ⟨by linarith [log_two_gt_d9],?_⟩
      intro j hj hne
      split
      · rename_i hd
        have hu := erase_gain hc ha hb hd hv hq.1.1 (hl A ha j hj)
          (hl _ (hb.legal_erase ha) j (mem_erase.mpr ⟨hne,hj⟩))
        have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ log 2 / 2 by linarith [log_two_gt_d9])
        linarith [log_two_gt_d9,log_three_lt_d9]
      rw [add_zero]
      exact score_erase_le hq.1.1 hj hne
    intro hnb
    unfold splitBottom at hnb
    push Not at hnb
    obtain ⟨w,hw,hd⟩ := hnb
    have := internal_score hd.1 hw hv hq.1 hτ (hl A ha)
    linarith [log_two_lt_d9,log_three_lt_d9]
  choose h h₁ h₂ h₃ using fun i => mixture_erasure (he i) (hg i)
  exact ⟨h,h₁,h₂,h₃⟩

end
end Rigidity
