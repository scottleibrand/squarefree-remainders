import Rigidity.ConvRetain
import Rigidity.ConvSort
import Rigidity.Bridge

/-! Conditional distribution of the difference at a retained split.
The local input is a statement about actual conditional atom masses,
including the single and zero free-child cases. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {i : Fin k} {A : SplitSet k}
  {τ : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

def keptHistory (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (A : SplitSet k)
    (v : Slot k) (x y : BitColumn k) : Prop :=
  ∀ i ∈ A, τ v < τ i → splitLetter L i x = splitLetter L i y

theorem keptHistory_equiv : Equivalence (keptHistory L τ A v) :=
  ⟨fun _ _ _ _ => rfl,fun h i hi hp => (h i hi hp).symm,
    fun h h' i hi hp => (h i hi hp).trans (h' i hi hp)⟩

def childFree (L : SplitRows k) (A : SplitSet k) (v : Slot k) (b : Bool)
    (x : BitColumn k) : Prop :=
  ∀ w ∈ A, splitAncestor L v w → L.bit (L.left w) v = b → splitLetter L w x = 0

def letterCode (L : SplitRows k) (v : Slot k) (x : BitColumn k) : Fin 3 :=
  if splitLetter L v x = 0 then 0 else if splitLetter L v x = 1 then 1 else 2

theorem letterCode_iff {x y : BitColumn k} :
    letterCode L v x = letterCode L v y ↔ splitLetter L v x = splitLetter L v y := by
  unfold letterCode splitLetter liftBits
  cases x (L.right v) <;> cases x (L.left v) <;>
    cases y (L.right v) <;> cases y (L.left v) <;> norm_num

def retainedAtoms (L : SplitRows k) (τ : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ)
    (A : SplitSet k) (v : Slot k) (x : BitColumn k) :=
  reverseAtom q (keptHistory L τ A v) (letterCode L v) x

def branchLaw (f g : Prop) (r : Fin 3 → ℝ) : Prop :=
  if f ∧ g then ∃ t, 1/3 ≤ t ∧ t ≤ 1/2 ∧ r = stepProb (.bothFree t)
    else ((f ∨ g) → r 0 = 1/2) ∧ ∃ σ : Equiv.Perm (Fin 3),
      ∀ a, r a = stepProb (if f ∨ g then .fair else .forced) (σ a)

def optimalBranches (k : ℕ) : Prop :=
  ∀ (L : SplitRows k), canonicalRows L → ∀ p ∈ conePrices L, (∀ j, 0 < p j) →
  ∀ (i : Fin k) (τ : Equiv.Perm (Slot k)), (∀ a b, p a < p b → τ a < τ b) →
  ∀ q ∈ splitLaws L i.val, priceEval p (splitGradient L i.val τ q) = splitPressure L i.val p →
  ∀ A, legalSplits L i A → ∀ v ∈ A, ∀ x, 0 < q x →
    branchLaw (childFree L A v false x) (childFree L A v true x) (retainedAtoms L τ q A v x)

private theorem cross (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x * log y - x * log x ≤ y - x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub,mul_sub, mul_div_cancel₀ _ hx.ne',mul_one] at h
  exact h

theorem bothFree_bounds {t : ℝ} (hl : 1/3 ≤ t) (hu : t ≤ 1/2) :
    (3/2)*log 2 ≤ stepCredit (.bothFree t) ∧ stepCredit (.bothFree t) ≤ log 3 := by
  have hp : 0 < t := by linarith
  have hq : 0 < (1-t)/2 := by linarith
  have hh : log (1/2) = -log 2 := by rw [one_div,log_inv]
  have hf : log (1/4) = -(2*log 2) := by
    rw [one_div,log_inv,show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    ring
  have ht : log (1/3) = -log 3 := by rw [one_div,log_inv]
  unfold stepCredit
  constructor
  · have h := cross (1/2) t (by norm_num) hp
    have g := cross (1/4) ((1-t)/2) (by norm_num) hq
    rw [hh] at h; rw [hf] at g
    have m := mul_nonneg (sub_nonneg.mpr hu)
      (sub_nonneg.mpr (log_le_log hq (show (1-t)/2 ≤ t by linarith)))
    linarith
  have h := cross t (1/3) hp (by norm_num)
  have g := cross ((1-t)/2) (1/3) hq (by norm_num)
  rw [ht] at h g
  linarith


def freeCount (f : Prop) : ℝ := if f then 1 else 0

theorem branchLaw.bounds {f g : Prop} {r : Fin 3 → ℝ} (h : branchLaw f g r) :
    (2*log 2-log 3) + (freeCount f + freeCount g)*(log 3-log 2) ≥ reverseEntropy r ∧
      (freeCount f + freeCount g)*((3/4)*log 2) ≤ reverseEntropy r ∧
      (f → (1+freeCount g/2)*log 2 ≤ reverseEntropy r) ∧
      (g → (1+freeCount f/2)*log 2 ≤ reverseEntropy r) ∧
      (f ∧ g → r 0 ≤ 1/2) := by
  unfold branchLaw at h
  split at h
  · rename_i hfg
    obtain ⟨t,hl,hu,rfl⟩ := h
    obtain ⟨lo,hi⟩ := bothFree_bounds hl hu
    rw [step_entropy]
    simp only [freeCount,hfg.1,hfg.2,↓reduceIte]
    refine ⟨by linarith,by linarith,fun _ => by linarith,fun _ => by linarith,?_⟩
    intro _
    simpa [stepProb] using hu
  rename_i hfg
  obtain ⟨_,σ,hσ⟩ := h
  have he : reverseEntropy r = stepCredit (if f ∨ g then .fair else .forced) := by
    rw [← step_entropy]
    unfold reverseEntropy
    simp_rw [hσ]
    congr 1
    exact Equiv.sum_comp σ (fun a =>
      let t := stepProb (if f ∨ g then .fair else .forced) a
      t * log t)
  rw [he]
  by_cases hf : f <;> by_cases hg : g <;> simp [freeCount,hf,hg,stepCredit] at *
    <;> repeat' first | constructor | linarith [log_two_gt_d9,log_three_lt_d9]

theorem retainedScore_eq (hq : ∀ x, 0 ≤ q x) (hv : v ∈ A) :
    retainedScore L τ q A v =
      ∑ x, q x * reverseEntropy (retainedAtoms L τ q A v x) := by
  have he : (fun x y => splitLetter L v x = splitLetter L v y) =
      sameOutcome (letterCode L v) := by
    funext x y
    exact propext letterCode_iff.symm
  unfold retainedScore
  dsimp only
  rw [ite_eq_left hv]
  change partitionEntropy q (joint (fun x y => splitLetter L v x = splitLetter L v y)
    (keptHistory L τ A v)) - partitionEntropy q (keptHistory L τ A v) = _
  rw [he]
  exact reverseEntropy_identity q hq _ keptHistory_equiv _

theorem score_erase_le (hq : ∀ x, 0 ≤ q x) (hv : v ∈ A) (hne : v ≠ w) :
    retainedScore L τ q A v ≤ retainedScore L τ q (A.erase w) v := by
  unfold retainedScore
  dsimp only
  rw [ite_eq_left hv,ite_eq_left (mem_erase.mpr ⟨hne,hv⟩)]
  have he : Equivalence (fun x y => splitLetter L v x = splitLetter L v y) :=
    ⟨fun _ => rfl,fun h => h.symm,fun h h' => h.trans h'⟩
  exact conditioning_nonnegative_law q hq _ (keptHistory L τ (A.erase w) v)
    (keptHistory L τ A v) he keptHistory_equiv keptHistory_equiv
    (fun _ _ h j hj => h j (mem_of_mem_erase hj))


theorem splitAncestor.trans_child {u : Slot k} (h : splitAncestor L v w)
    (h' : splitAncestor L w u) :
    splitAncestor L v u ∧ L.bit (L.left u) v = L.bit (L.left w) v :=
  ⟨⟨lt_trans h.1 h'.1,fun j hj =>
    (h.2 j hj).trans (h'.2 j (lt_trans hj h.1))⟩,(h'.2 v h.1).symm⟩

theorem splitBottom.no_descendant (ha : legalSplits L i A) (hb : splitBottom L v A)
    (hw : w ∈ A) : ¬ splitAncestor L v w := by
  intro hd
  obtain ⟨u,hu,hm⟩ := (A.filter (splitAncestor L v)).exists_min_image (fun t => t.val)
    ⟨w,mem_filter.mpr ⟨hw,hd⟩⟩
  obtain ⟨hu,hvu⟩ := mem_filter.mp hu
  refine hb u hu ⟨hvu,?_⟩
  rintro ⟨t,hvt,htu⟩
  exact (not_le_of_gt (show t.val < u.val from htu.1))
    (hm t (mem_filter.mpr ⟨ha.ancestor htu hu,hvt⟩))

theorem splitBottom.free (ha : legalSplits L i A) (hb : splitBottom L v A)
    (b : Bool) (x : BitColumn k) : childFree L A v b x :=
  fun _ hw h _ => (hb.no_descendant ha hw h).elim

theorem splitBottom.legal_erase (ha : legalSplits L i A) (hb : splitBottom L v A) :
    legalSplits L i (A.erase v) := by
  refine ⟨(erase_subset ..).trans ha.1,?_⟩
  intro u j hu hj
  have hj' := mem_of_mem_erase hj
  refine mem_erase.mpr ⟨?_,ha.2 _ _ hu hj'⟩
  rintro rfl
  exact hb j hj' hu


theorem directSplit.same_side {j : Slot k} (hc : canonicalRows L)
    (hd : directSplit L v w) (hj : splitAncestor L v j)
    (h : L.bit (L.left j) v = L.bit (L.left w) v) (hne : j ≠ w) :
    splitAncestor L w j := by
  have hl (u : Slot k) (hu : u < w) (_hu' : u < j) :
      L.bit (L.left j) u = L.bit (L.left w) u := by
    let S := univ.filter fun t => L.bit (L.left j) t ≠ L.bit (L.left w) t
    by_contra hne'
    obtain ⟨t,ht,hm⟩ := S.exists_min_image id ⟨u,mem_filter.mpr ⟨mem_univ _,hne'⟩⟩
    have htu : t ≤ u := hm u (mem_filter.mpr ⟨mem_univ _,hne'⟩)
    have hlt : v < t := by
      rcases lt_trichotomy v t with e | e | e
      · exact e
      · subst t; exact ((mem_filter.mp ht).2 h).elim
      exact ((mem_filter.mp ht).2 ((hj.2 t e).symm.trans (hd.1.2 t e))).elim
    have he (a : Slot k) (ha : a < t) : L.bit (L.left j) a = L.bit (L.left w) a := by
      by_contra hx
      exact ha.not_ge (hm a (mem_filter.mpr ⟨mem_univ _,hx⟩))
    have htw : splitAncestor L t w := by
      refine ⟨lt_of_le_of_lt htu hu,?_⟩
      by_cases hh : L.bit (L.left w) t = true
      · exact fun a ha => (hc t _ hh a ha).symm
      have hh' : L.bit (L.left j) t = true := by
        have ht' := (mem_filter.mp ht).2
        cases e : L.bit (L.left j) t
        · exact (ht' (e.trans (Bool.eq_false_iff.mpr hh).symm)).elim
        rfl
      exact fun a ha => (hc t _ hh' a ha).symm.trans (he a ha)
    exact hd.2 ⟨t,⟨hlt,fun a ha => (hd.1.2 a ha).trans (htw.2 a (lt_trans ha hlt)).symm⟩,htw⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hd.2 ⟨j,hj,hlt,fun u hu => hl u (lt_trans hu hlt) hu⟩).elim
  exact ⟨hlt,fun u hu => (hl u hu (lt_trans hu hlt)).symm⟩

theorem splitBottom.erase_child (hc : canonicalRows L) (ha : legalSplits L i A)
    (hb : splitBottom L w A) (hd : directSplit L v w) (x : BitColumn k) :
    childFree L (A.erase w) v (L.bit (L.left w) v) x := by
  intro j hj hj' h
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  exact (hb.no_descendant ha hj (hd.same_side hc hj' h hne)).elim

end
end Rigidity
