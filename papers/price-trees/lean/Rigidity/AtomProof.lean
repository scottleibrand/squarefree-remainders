import Rigidity.AtomRatio
import Rigidity.ConvAtomTransport

/-! Anti-concentration at an optimizer with a constant-column bonus.
Induction on histories uses the existence of a column outside W in the
current fibre. This allows arbitrary rational subspaces in the test. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k n : ℕ} {L : SplitRows k} {U : SplitSet k} {p : Prices k} {C : PressCuts p}
  {t : ℝ} {q : BitColumn k → ℝ} {W : RowSpace k}

theorem atom_ratio_history (hpos : ∀ i, 0 < p i)
    (ht : pressFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hW : pressMask L ⊤ U ≤ W)
    (d : ℕ) (x : BitColumn k) (hx : ∃ y ∈ atomHistory L n U C.order d x, liftBits y ∉ W) :
    atomRatio q W (atomHistory L n U C.order d x) := by
  induction d generalizing x with
  | zero =>
    obtain ⟨z,hz,hz'⟩ := hx
    unfold atomRatio
    have hs : atomMass q (atomTest W (atomHistory L n U C.order 0 x)) = 0 := by
      apply sum_eq_zero
      intro y _
      apply ite_eq_right
      intro hy
      apply hz'
      have he : pressLetters L U z y := fun j hj =>
        (hz.2 j hj (Nat.zero_le _)).symm.trans (hy.1.2 j hj (Nat.zero_le _))
      rw [pressLetters_eq] at he
      exact (W.sub_mem_iff_left hy.2).mp (hW he)
    rw [hs,mul_zero]
    exact mul_nonneg (by norm_num) (atomMass_nonneg hq.1.1 _)
  | succ d ih =>
    by_cases h : ∃ v ∈ U, (C.order v).val = d
    swap
    · rw [atomHistory_idle h] at hx ⊢
      exact ih x hx
    obtain ⟨v,hv,rfl⟩ := h
    let X := atomAfter L n U C v x
    obtain ⟨z,hz,hz'⟩ := hx
    have hf (y) (hy : y ∈ X) :
        atomHistory L n U C.order (C.order v).val y = atomPart X L v (letterCode L v y) :=
      atomHistory_step hv rfl hy
    by_cases he : ∀ y ∈ X, letterCode L v y = letterCode L v z
    · have hE : atomHistory L n U C.order (C.order v).val z = X := by
        rw [hf z hz]
        exact Set.ext fun y => ⟨fun h => h.1,fun h => ⟨h,he y h⟩⟩
      rw [← show _ = atomHistory L n U C.order ((C.order v).val+1) x from hE]
      exact ih z ⟨z,hE.symm ▸ hz,hz'⟩
    have hn : ¬atomLinked X (L.left v) (L.right v) := by
      intro h
      apply he
      intro y hy
      simp [letter_bit,bitCode,h y hy,h z hz]
    have hfree : atomFree X (L.left v) ∨ atomFree X (L.right v) := by
      by_contra! h
      apply he
      intro y hy
      have hl : y (L.left v) = z (L.left v) := by_contradiction fun e => h.1 ⟨y,hy,z,hz,e⟩
      have hr : y (L.right v) = z (L.right v) := by_contradiction fun e => h.2 ⟨y,hy,z,hz,e⟩
      rw [letter_bit,letter_bit,hl,hr]
    have hw := atom_weights (atom_transport k) hpos ht hq hm hv x hn hfree
    apply atomRatio_step hq.1.1 atomHistory_closed hn hw ⟨z,hz,hz'⟩
    intro a hbad
    obtain ⟨y,hy,hy'⟩ := hbad
    have e := hf _ hy.1
    rw [show letterCode L v y = a from hy.2] at e
    change atomRatio q W (atomPart X L v a)
    rw [← e]
    exact ih y ⟨y,by rw [e]; exact hy,hy'⟩


theorem atom_best_bound (hpos : ∀ i, 0 < p i)
    (ht : pressFloor p U t) (hq : q ∈ splitLaws L n)
    (hm : ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t q)
    (hW : pressMask L ⊤ U ≤ W) (hne : ¬rowSpace L n ≤ W) :
    blockMass q (sameCoset liftBits W) (pressBlack k) ≤ 2/3 := by
  let X := {y : BitColumn k | liftBits y ∈ rowSpace L n}
  have hx : ∃ y ∈ X, liftBits y ∉ W := by
    by_contra! h
    apply hne
    rw [← rowSpace_generated L n]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    exact h _ hy
  have he : atomHistory L n U C.order (k-1) (pressBlack k) = X := atomHistory_full le_rfl
  have h := atom_ratio_history hpos ht hq hm hW (k-1) (pressBlack k) (by rwa [he])
  rw [he] at h
  have ht' : atomMass q X = 1 := by
    refine Eq.trans ?_ hq.1.2
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ X
    · exact ite_eq_left hy
    rw [hq.2 _ hy]
    simp
  have hz : liftBits (pressBlack k) = 0 := by ext; simp [liftBits,pressBlack]
  have h₁ : blockMass q (sameCoset liftBits W) (pressBlack k) = atomMass q (atomTest W X) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ X
    · simp [atomTest,hy,sameCoset,hz]
    simp [hq.2 _ hy]
  unfold atomRatio at h
  rw [ht'] at h
  rw [h₁]
  linarith

theorem pressOpt_atom (_hc : canonicalRows L) (_hn : n ≤ k-1) (_hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i)
    (a : Finset (Slot k) → ℝ → BitColumn k → ℝ)
    (legal : ∀ U t, a U t ∈ splitLaws L n)
    (best : ∀ U, pressPiece L U → ∀ t, pressFloor p U t →
      ∀ μ ∈ splitLaws L n, C.objective L U t μ ≤ C.objective L U t (a U t)) :
    ∀ U, pressPiece L U → ∀ t, pressFloor p U t → ∀ W : RowSpace k,
      pressMask L ⊤ U ≤ W → ¬rowSpace L n ≤ W →
      blockMass (a U t) (sameCoset liftBits W) (pressBlack k) ≤ 2/3 :=
  fun U hU t ht _ hW hne => atom_best_bound hpos ht (legal U t) (best U hU t ht) hW hne

end
end Rigidity
