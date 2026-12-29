import Rigidity.ConvAtoms

/-! Equivalence between prefix-labelled trees and split rows.
The right bit at an ancestor records the next letter. -/
namespace Rigidity
noncomputable section
variable {k : ℕ}

structure SpectralLabels (L : SplitRows k) (W : Slot k → List Bool) : Prop where
  canonical : canonicalRows L
  inj : Function.Injective W
  closed : ∀ i u, u <+: W i → ∃ j, W j = u
  ancestor : ∀ i j, splitAncestor L i j ↔ W i <+: W j ∧ i ≠ j
  right : ∀ i j, L.bit (L.left j) i = true ↔ W i ++ [true] <+: W j

variable {L : SplitRows k} {W : Slot k → List Bool} {i j : Slot k}

theorem spectral_prefix_lt {u v : List Bool} (h : u <+: v) (hne : u ≠ v) :
    u.length < v.length := by
  obtain ⟨(_|⟨b,w⟩),rfl⟩ := h
  · simp at hne
  simp

theorem SpectralLabels.direct (h : SpectralLabels L W) :
    directSplit L i j ↔ W j = W i ++ [L.bit (L.left j) i] := by
  constructor
  · intro hd
    obtain ⟨⟨w,e⟩,hne⟩ := (h.ancestor i j).mp hd.1
    cases w with
    | nil => exact (hne (h.inj (by simpa using e))).elim
    | cons b w =>
      obtain ⟨t,ht⟩ := h.closed j (W i ++ [b]) ⟨w,by simpa using e⟩
      have ht' : t = j := by
        by_contra he
        apply hd.2
        refine ⟨t,(h.ancestor _ _).mpr ⟨⟨[b],ht.symm⟩,?_⟩,
          (h.ancestor _ _).mpr ⟨⟨w,by rw [ht];simpa using e⟩,he⟩⟩
        rintro rfl
        simpa using congrArg List.length ht
      subst t
      rw [ht]
      have hb : L.bit (L.left j) i = b := by
        cases b
        · apply Bool.eq_false_iff.mpr
          rw [Ne,h.right,ht]
          simp
        exact (h.right _ _).mpr (by rw [ht])
      rw [hb]
  intro h'
  refine ⟨(h.ancestor _ _).mpr ⟨⟨_,h'.symm⟩,?_⟩,?_⟩
  · rintro rfl
    simpa using congrArg List.length h'
  rintro ⟨t,ht,hj⟩
  have a := (h.ancestor _ _).mp ht
  have b := (h.ancestor _ _).mp hj
  have ha := spectral_prefix_lt a.1 (h.inj.ne a.2)
  have hb := spectral_prefix_lt b.1 (h.inj.ne b.2)
  rw [h',List.length_append] at hb
  simp at hb
  omega

end
end Rigidity
