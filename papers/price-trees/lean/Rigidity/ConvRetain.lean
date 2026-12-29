import Rigidity.ConvDelayInputs

/-! Projection after postponing splits. Only the orientation hypothesis
is used to prove that both endpoints of a retained edge keep their bits. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {A : SplitSet k} {i : Fin k} {u v : Slot k}

theorem legalSplits.ancestor {u v : Slot k} (ha : legalSplits L i A)
    (hu : splitAncestor L u v) (hv : v ∈ A) : u ∈ A := by
  by_cases he : directSplit L u v
  · exact ha.2 _ _ he hv
  obtain ⟨w,h₁,h₂⟩ : ∃ w, splitAncestor L u w ∧ splitAncestor L w v := by
    by_contra h; exact he ⟨hu,h⟩
  exact legalSplits.ancestor ha h₁ (legalSplits.ancestor ha h₂ hv)
termination_by v.val - u.val
decreasing_by
  all_goals
    have h1 : u.val < w.val := h₁.1
    have h2 : w.val < v.val := h₂.1
    omega

theorem canonicalRows.later_false (hc : canonicalRows L) (hu : v < u) :
    L.bit (L.left v) u = false := by
  by_contra! h
  have hl : L.bit (L.left v) u = true := by simpa using h
  have hr := (L.off v u hu.ne').symm.trans hl
  have he := (hc u _ hl v hu).trans (hc u _ hr v hu).symm
  rw [L.first,L.second] at he
  contradiction

theorem canonicalRows.left_true (hc : canonicalRows L)
    (hu : L.bit (L.left v) u = true) : splitAncestor L u v := by
  rcases lt_trichotomy u v with h | h | h
  · exact ⟨h,fun j hj => (hc u _ hu j hj).symm⟩
  · subst u; rw [L.first] at hu; contradiction
  rw [hc.later_false h] at hu; contradiction

def retainedBits (L : SplitRows k) (A : SplitSet k) (x : BitColumn k) : BitColumn k :=
  fun z => Function.extend L.bit x (fun _ => false) (fun j => if j ∈ A then L.bit z j else false)

theorem retainedBits_apply {x : BitColumn k} {z : Fin k}
    (h : ∀ j, L.bit z j = true → j ∈ A) : retainedBits L A x z = x z := by
  have he : (fun j => if j ∈ A then L.bit z j else false) = L.bit z := by
    funext j
    by_cases hj : j ∈ A
    · simp [hj]
    simp [hj,show L.bit z j = false by simpa using mt (h j) hj]
  unfold retainedBits
  rw [he,L.distinct.extend_apply]

theorem retainedBits_eq (hc : canonicalRows L) (ha : legalSplits L i A)
    (x : BitColumn k) (v : Slot k) :
    splitLetter L v (retainedBits L A x) = if v ∈ A then splitLetter L v x else 0 := by
  by_cases hv : v ∈ A
  · have hl (j) (h : L.bit (L.left v) j = true) := ha.ancestor (hc.left_true h) hv
    have hr (j) (h : L.bit (L.right v) j = true) : j ∈ A := by
      by_cases hj : j = v
      · exact hj.symm ▸ hv
      exact hl j ((L.off v j hj).trans h)
    simp [hv,splitLetter,liftBits,retainedBits_apply hl,retainedBits_apply hr]
  have he : retainedBits L A x (L.left v) = retainedBits L A x (L.right v) := by
    unfold retainedBits
    congr 1
    funext j
    by_cases hj : j = v
    · simp [hj,hv]
    simp [L.off v j hj]
  simp [hv,splitLetter,liftBits,he]

end
end Rigidity
