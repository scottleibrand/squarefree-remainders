import Rigidity.BottomTangent

/-! Erasing a bottom slot gains at least half a bit times the probability
that its letter was nonzero. The argument only uses the branch laws
before and after erasure, and needs no uniqueness of the maximizing law. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k} {v w : Slot k}
  {q : BitColumn k → ℝ} {τ : Equiv.Perm (Slot k)}

private theorem local_gain (hc : canonicalRows L) (ha : legalSplits L i A)
    (hb : splitBottom L w A) (hd : directSplit L v w) (hw : w ∈ A)
    (x : BitColumn k)
    (hb₁ : branchLaw (childFree L A v false x) (childFree L A v true x)
      (retainedAtoms L τ q A v x))
    (hb₂ : branchLaw (childFree L (A.erase w) v false x) (childFree L (A.erase w) v true x)
      (retainedAtoms L τ q (A.erase w) v x)) :
    reverseEntropy (retainedAtoms L τ q A v x) +
      log 2 / 2 * (1 - @ite ℝ (letterCode L w x = 0) (Classical.propDecidable _) 1 0) ≤
    reverseEntropy (retainedAtoms L τ q (A.erase w) v x) +
      atomSlope (retainedAtoms L τ q (A.erase w) v x) *
        (retainedAtoms L τ q A v x 0 - retainedAtoms L τ q (A.erase w) v x 0) := by
  have h (b : Bool) :
      childFree L A v b x ↔ childFree L (A.erase w) v b x ∧
        (L.bit (L.left w) v = b → letterCode L w x = 0) := by
    refine ⟨fun hh => ⟨fun j hj => hh j (mem_of_mem_erase hj),fun h' => ?_⟩,?_⟩
    · simp [letterCode,hh w hw hd.1 h']
    rintro ⟨hh,hz⟩ j hj hj' h'
    by_cases he : j = w
    · subst j
      by_contra hn
      have ho := hz h'
      unfold letterCode at ho
      split at ho <;> first | contradiction | split at ho <;> contradiction
    exact hh j (mem_erase.mpr ⟨he,hj⟩) hj' h'
  have he := hb.erase_child hc ha hd x
  apply bottom_condition hb₁ hb₂
  all_goals
    try simp only [h false,h true]
    cases ho : L.bit (L.left w) v <;> rw [ho] at he <;> simp_all only [Bool.false_eq_true,
      Bool.true_eq_false] <;> tauto

theorem erase_gain (hc : canonicalRows L) (ha : legalSplits L i A)
    (hb : splitBottom L w A) (hd : directSplit L v w) (hw : w ∈ A)
    (hq : ∀ x, 0 ≤ q x)
    (hb₁ : ∀ x, 0 < q x → branchLaw (childFree L A v false x) (childFree L A v true x)
      (retainedAtoms L τ q A v x))
    (hb₂ : ∀ x, 0 < q x → branchLaw (childFree L (A.erase w) v false x)
      (childFree L (A.erase w) v true x) (retainedAtoms L τ q (A.erase w) v x)) :
    retainedScore L τ q A v + log 2 / 2 * (∑ x, q x * (1 - retainedAtoms L τ q A w x 0)) ≤
      retainedScore L τ q (A.erase w) v := by
  have hv := ha.2 v w hd hw
  let g x := atomSlope (retainedAtoms L τ q (A.erase w) v x)
  have hg (x y) (h : keptHistory L τ (A.erase w) v x y) : g x = g y :=
    congrArg atomSlope (bottom_atom_const keptHistory_equiv _ h)
  have hg' (x y) (h : keptHistory L τ A v x y) : g x = g y :=
    hg x y fun j hj => h j (mem_of_mem_erase hj)
  have h₁ := bottom_atom_weight hq keptHistory_equiv (letterCode L v) 0 g hg
  have h₂ := bottom_atom_weight hq keptHistory_equiv (letterCode L v) 0 g hg'
  have h₃ := bottom_atom_weight hq (keptHistory_equiv (L := L) (τ := τ) (A := A) (v := w))
    (letterCode L w) 0 (fun _ => 1) (fun _ _ _ => rfl)
  simp only [one_mul] at h₃
  have h := sum_le_sum (s := univ) fun x _ =>
    show q x * (reverseEntropy (retainedAtoms L τ q A v x) +
       log 2 / 2 * (1 - @ite ℝ (letterCode L w x = 0) (Classical.propDecidable _) 1 0)) ≤
      q x * (reverseEntropy (retainedAtoms L τ q (A.erase w) v x) +
       g x * (retainedAtoms L τ q A v x 0 - retainedAtoms L τ q (A.erase w) v x 0)) from by
        rcases (hq x).eq_or_lt with hx|hx
        · simp [←hx]
        exact mul_le_mul_of_nonneg_left
          (local_gain hc ha hb hd hw x (hb₁ x hx) (hb₂ x hx)) hx.le
  rw [retainedScore_eq hq hv,retainedScore_eq hq (mem_erase.mpr ⟨hd.1.1.ne,hv⟩)]
  simp only [retainedAtoms,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
    h₁,h₂,h₃] at h ⊢
  simp only [sub_self,add_zero] at h
  simp_rw [← mul_assoc, mul_comm _ (log 2 / 2)] at h
  simpa only [mul_assoc,← mul_sum] using h

end
end Rigidity
