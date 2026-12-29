import Rigidity.AtomCompare

/-! Pass the anti-concentration bound backwards across one observation.
If all three fibres obey the bound there is nothing to prove.
An exceptional fibre is wholly in W, so the rectangle constraint and
the comparison of letter probabilities apply. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {v : Slot k}
  {X : Set (BitColumn k)} {q : BitColumn k → ℝ} {W : RowSpace k}

private theorem atom_overflow (hq : ∀ x, 0 ≤ q x)
    (h : ∀ a, (∃ y ∈ atomPart X L v a, liftBits y ∉ W) →
      atomRatio q W (atomPart X L v a))
    {a : Fin 3} (hf : ¬atomRatio q W (atomPart X L v a)) :
    atomHit X W (atomLetter L v a) ∧ atomPure X W (atomLetter L v a) := by
  constructor
  · by_contra he
    apply hf
    have h₀ : atomMass q (atomTest W (atomPart X L v a)) = 0 := atomMass_zero he
    unfold atomRatio
    rw [h₀,mul_zero]
    exact mul_nonneg (by norm_num) (atomMass_nonneg hq _)
  intro y hy hy'
  exact by_contradiction fun e => hf (h _ ⟨y,⟨hy,hy'⟩,e⟩)

private theorem no_zero_mass (hq : ∀ x, 0 ≤ q x)
    (h : atomWeights q X L v)
    (he : ¬atomHit X W (atomEqual (L.left v) (L.right v))) :
    atomRatio q W X := by
  have hz : atomMass q (atomTest W (atomPart X L v 0)) = 0 := by
    unfold atomPart
    rw [atom_zero_letter]
    exact atomMass_zero he
  have hm : atomNonzero (atomTest W X) L v = atomTest W (atomNonzero X L v) := by
    ext; simp [atomNonzero,atomTest,and_assoc,and_comm]
  have hs : atomMass q (atomNonzero X L v) ≤ 2 * atomMass q (atomPart X L v 0) := by
    rw [atomMass_split _ _ _ _ true]
    linarith [h.sign true,h.sign (!true)]
  unfold atomRatio
  rw [atomMass_add q _ L v,atomMass_add q X L v,atom_test_part,hz,hm]
  linarith [atomMass_sub hq W (atomNonzero X L v)]

theorem atomRatio_step (hq : ∀ x, 0 ≤ q x)
    (hc : atomClosed X) (hn : ¬atomLinked X (L.left v) (L.right v))
    (hw : atomWeights q X L v) (hx : ∃ y ∈ X, liftBits y ∉ W)
    (h : ∀ a, (∃ y ∈ atomPart X L v a, liftBits y ∉ W) →
      atomRatio q W (atomPart X L v a)) : atomRatio q W X := by
  obtain ⟨x,hx,hbad⟩ := hx
  by_cases hz : atomRatio q W (atomPart X L v 0)
  swap
  · have h' := atom_overflow hq h hz
    rw [atom_zero_letter] at h'
    have hs := atom_zero_pure hc hn hx hbad h'.1 h'.2
    have ht : atomMass q (atomNonzero (atomTest W X) L v) = 0 := by
      apply sum_eq_zero
      intro y _
      refine ite_eq_right fun hy => hs ⟨y,hy.1.1,?_,hy.1.2⟩
      rw [←atom_zero_letter (L := L) (v := v)]
      exact hy.2
    unfold atomRatio
    rw [atomMass_add q _ L v,atomMass_add q X L v,atom_test_part,ht]
    linarith [atomMass_sub hq W (atomPart X L v 0),hw.zero]
  by_cases hs : ∀ b, atomRatio q W (atomPart X L v (signIndex b))
  · unfold atomRatio at *
    rw [atomMass_add q _ L v,atomMass_add q X L v,atomMass_split _ _ _ _ true,
      atomMass_split _ X _ _ true,atom_test_part,atom_test_part,atom_test_part]
    linarith [hs true,hs (!true)]
  push Not at hs
  obtain ⟨b,hb⟩ := hs
  have h' := atom_overflow hq h hb
  rw [atom_sign_letter] at h'
  by_cases he : atomHit X W (atomEqual (L.left v) (L.right v))
  swap
  · exact no_zero_mass hq hw he
  obtain ⟨hi,hj,hopp⟩ := atom_sign_pure hc hn hx hbad h'.1 h'.2 he
  have h₀ : atomMass q (atomTest W (atomPart X L v (signIndex (!b)))) = 0 := by
    unfold atomPart
    rw [atom_sign_letter]
    exact atomMass_zero hopp
  unfold atomRatio at hz ⊢
  rw [atomMass_add q _ L v,atomMass_add q X L v,atomMass_split _ _ _ _ b,
    atomMass_split _ X _ _ b,atom_test_part,atom_test_part,atom_test_part,h₀]
  linarith [hw.swap hi hj b,atomMass_nonneg hq (atomPart X L v (signIndex b)),
    atomMass_sub hq W (atomPart X L v (signIndex b))]

end
end Rigidity
