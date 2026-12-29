import Rigidity.ConvAtoms

/-! Entropy and mass estimates averaged over actual retained histories. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

private theorem average_le {Ω : Type} [Fintype Ω] {q : Ω → ℝ}
    (hq : q ∈ probVectors Ω) {f : Ω → ℝ} {c : ℝ}
    (hf : ∀ x, 0 < q x → f x ≤ c) : ∑ x, q x * f x ≤ c := by
  calc
    _ ≤ ∑ x, q x * c := by
      refine sum_le_sum fun x _ => ?_
      rcases (hq.1 x).eq_or_lt with h|h
      · simp [← h]
      exact mul_le_mul_of_nonneg_left (hf x h) h.le
    _ = c := by rw [← sum_mul,hq.2,one_mul]

private theorem le_average {Ω : Type} [Fintype Ω] {q : Ω → ℝ}
    (hq : q ∈ probVectors Ω) {f : Ω → ℝ} {c : ℝ}
    (hf : ∀ x, 0 < q x → c ≤ f x) : c ≤ ∑ x, q x * f x := by
  have h := average_le hq (f := fun x => -f x) (c := -c) (fun x h => neg_le_neg (hf x h))
  simpa using h

theorem bottom_score (ha : legalSplits L i A) (hb : splitBottom L v A)
    (hv : v ∈ A) (hq : q ∈ probVectors (BitColumn k))
    (hl : ∀ x, 0 < q x → branchLaw (childFree L A v false x)
      (childFree L A v true x) (retainedAtoms L τ q A v x)) :
    (3/2)*log 2 ≤ retainedScore L τ q A v ∧ retainedScore L τ q A v ≤ log 3 ∧
      1/2 ≤ ∑ x, q x * (1 - retainedAtoms L τ q A v x 0) := by
  rw [retainedScore_eq hq.1 hv]
  have he (x) (hx : 0 < q x) := (hl x hx).bounds
  refine ⟨le_average hq ?_,average_le hq ?_,le_average hq ?_⟩
  · intro x hx
    have h := (he x hx).2.1
    simp only [freeCount,hb.free ha,↓reduceIte] at h
    linarith
  · intro x hx
    have h := (he x hx).1
    simp only [freeCount,hb.free ha,↓reduceIte] at h
    linarith
  · intro x hx
    linarith [(he x hx).2.2.2.2 ⟨hb.free ha _ _,hb.free ha _ _⟩]

theorem retainedAtoms_sum {f : BitColumn k → ℝ}
    (hf : ∀ x y, keptHistory L τ A v x y → f x = f y)
    (hq : ∀ x, 0 ≤ q x) :
    ∑ x, q x * (f x * retainedAtoms L τ q A v x 0) =
      ∑ x, q x * (if splitLetter L v x = 0 then f x else 0) := by
  let R := keptHistory L τ A v
  have hr : Equivalence R := keptHistory_equiv
  unfold retainedAtoms reverseAtom
  simp_rw [div_eq_mul_inv,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hy : letterCode L v y = 0 ↔ splitLetter L v y = 0 := by
    unfold letterCode
    split_ifs <;> simp_all
  calc
    _ = blockMass q R y * ((if splitLetter L v y = 0 then q y else 0) *
        (f y * (blockMass q R y)⁻¹)) := by
      conv_rhs => lhs; unfold blockMass
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : R x y
      · have e := blockMassEq q R hr h
        unfold R at e h
        have h' : keptHistory L τ A v y x := hr.symm h
        simp only [R,h,h',true_and,hy,ite_true,hf x y h,e]
        ring
      have h' : ¬ R y x := fun a => h (hr.symm a)
      unfold R at h h'
      simp [R,h,h']
    _ = _ := by
      by_cases hz : q y = 0
      · simp [hz]
      have hp : 0 < blockMass q R y := by
        apply sum_pos'
        · exact fun z _ => by split <;> simp [hq z]
        exact ⟨y,mem_univ _,by simp [hr.refl y,lt_of_le_of_ne (hq y) (Ne.symm hz)]⟩
      split <;> field_simp
      simp



theorem childFree.congr {x y : BitColumn k} {b : Bool}
    (hτ : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hxy : keptHistory L τ A v x y) :
    childFree L A v b x ↔ childFree L A v b y := by
  constructor
  · exact fun h j hj had hb => (hxy j hj (hτ _ _ had)).symm.trans (h j hj had hb)
  exact fun h j hj had hb => (hxy j hj (hτ _ _ had)).trans (h j hj had hb)

theorem childFree.bound (hd : splitAncestor L v w) (hw : w ∈ A)
    (hq : q ∈ probVectors (BitColumn k))
    (hτ : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ x, 0 < q x → branchLaw (childFree L A w false x)
      (childFree L A w true x) (retainedAtoms L τ q A w x)) :
    ∑ x, q x * freeCount (childFree L A v (L.bit (L.left w) v) x) ≤ 1/2 := by
  let e x := childFree L A w false x ∧ childFree L A w true x
  have hf (x y) (hxy : keptHistory L τ A w x y) : freeCount (e x) = freeCount (e y) := by
    have he : e x ↔ e y := and_congr (childFree.congr hτ hxy) (childFree.congr hτ hxy)
    rw [he]
  calc
    _ ≤ ∑ x, q x * (if splitLetter L w x = 0 then freeCount (e x) else 0) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hq.1 x)
      by_cases h : childFree L A v (L.bit (L.left w) v) x
      · have he : e x := by
          have h₀ (b) : childFree L A w b x := by
            intro u hu ha _
            exact h u hu (hd.trans_child ha).1 (hd.trans_child ha).2
          exact ⟨h₀ _,h₀ _⟩
        simp [freeCount,h,he,h w hw hd rfl]
      simp only [freeCount,h,↓reduceIte]
      split_ifs <;> norm_num
    _ ≤ 1/2 := by
      rw [← retainedAtoms_sum hf hq.1]
      refine average_le hq (fun x hx => ?_)
      by_cases h : e x
      · simpa [h,freeCount] using (hl x hx).bounds.2.2.2.2 h
      norm_num [freeCount,h]


theorem internal_score (hd : splitAncestor L v w) (hw : w ∈ A) (hv : v ∈ A)
    (hq : q ∈ probVectors (BitColumn k))
    (hτ : ∀ i j, splitAncestor L i j → τ i < τ j)
    (hl : ∀ j ∈ A, ∀ x, 0 < q x → branchLaw (childFree L A j false x)
      (childFree L A j true x) (retainedAtoms L τ q A j x)) :
    retainedScore L τ q A v ≤ (log 2 + log 3)/2 := by
  let b := L.bit (L.left w) v
  let f x := freeCount (childFree L A v b x)
  have ht : 0 ≤ log 3 - log 2 := by linarith [log_two_lt_d9,log_three_gt_d9]
  have hm : ∑ x, q x * f x ≤ 1/2 := childFree.bound hd hw hq hτ (hl w hw)
  rw [retainedScore_eq hq.1 hv]
  calc
    _ ≤ ∑ x, q x * (log 2 + f x * (log 3 - log 2)) := by
      refine sum_le_sum fun x _ => ?_
      rcases (hq.1 x).eq_or_lt with hx|hx
      · simp [← hx]
      apply mul_le_mul_of_nonneg_left _ hx.le
      have h := (hl v hv x hx).bounds.1
      have hb : freeCount (childFree L A v false x) + freeCount (childFree L A v true x) ≤
          f x + 1 := by
        have le_one (P : Prop) : freeCount P ≤ 1 := by unfold freeCount; split <;> norm_num
        unfold f
        cases b
        · exact add_le_add le_rfl (le_one _)
        rw [add_comm]
        exact add_le_add le_rfl (le_one _)
      linarith [mul_le_mul_of_nonneg_right hb ht]
    _ ≤ _ := by
      simp_rw [mul_add, ← mul_assoc]
      rw [sum_add_distrib,← sum_mul,← sum_mul,hq.2]
      linarith [mul_le_mul_of_nonneg_right hm ht]

end
end Rigidity
