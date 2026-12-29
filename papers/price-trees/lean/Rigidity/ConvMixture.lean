import Rigidity.ConvAtomBounds

/-! Lifting the erasure inequalities through convex decompositions of
maximizing gradients. The chronological law at each positive weight
remains a sorted maximizing law on the original space. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {i : Fin k}

def stageErasure (L : SplitRows k) (i : Fin k) (h : SplitSet k → Prices k) :=
  ∀ A, legalSplits L i A → ∀ v ∈ A,
    (splitBottom L v A → 1 < h A v ∧
      ∀ j ∈ A, j ≠ v → h A j +
        (if directSplit L j v then (7/5)*(h A v-1) else 0) ≤ h (A.erase v) j) ∧
    (¬ splitBottom L v A → h A v ≤ 1)

theorem stageErasure.sum {J : Type} [Fintype J] (t : J → ℝ) (ht : ∀ j, 0 < t j)
    (hs : ∑ j, t j = 1) {h : J → SplitSet k → Prices k} (hh : ∀ j, stageErasure L i (h j)) :
    stageErasure L i (∑ j, t j • h j) := by
  have : Nonempty J := by
    by_contra! h
    simp at hs
  intro A ha v hv
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro hb
    have hl j := (hh j A ha v hv).1 hb
    constructor
    · conv_lhs => rw [← hs]
      exact sum_lt_sum_of_nonempty univ_nonempty fun j _ => lt_mul_of_one_lt_right (ht j) (hl j).1
    intro u hu hne
    have hle := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left ((hl j).2 u hu hne) (ht j).le
    by_cases hd : directSplit L u v
    · simp only [hd,↓reduceIte,mul_add,sum_add_distrib] at hle ⊢
      have hsum : (∑ j, t j * (7/5 * (h j A v - 1))) = 7/5 * ((∑ j, t j * h j A v) - 1) := by
        simp_rw [mul_left_comm (t _) (7/5),mul_sub (t _),mul_one]
        rw [← mul_sum,sum_sub_distrib,hs]
      rwa [hsum] at hle
    simpa [hd] using hle
  intro hnb
  exact le_trans (sum_le_sum fun j _ =>
    mul_le_of_le_one_right (ht j).le ((hh j A ha v hv).2 hnb)) hs.le

theorem retainedScore_initial (L : SplitRows k) (π : Equiv.Perm (Slot k)) (q : BitColumn k → ℝ)
    (i : Fin k) : retainedScore L π q (initialSplits i) = splitGradient L i.val π q := by
  ext v
  have he : keptHistory L π (initialSplits i) v = splitLater L i.val π v := by
    funext x y
    simp [keptHistory,initialSplits,splitLater]
  unfold keptHistory at he
  unfold retainedScore splitGradient
  dsimp only
  rw [he]
  simp [initialSplits,splitLater]

theorem mixture_erasure
    (he : ∀ (π : Equiv.Perm (Slot k)), (∀ v w, p v < p w → π v < π w) →
      ∀ q ∈ splitLaws L i.val, priceEval p (splitGradient L i.val π q) = splitPressure L i.val p →
        stageErasure L i (retainedScore L π q))
    {g : Prices k} (hg : g ∈ convexHull ℝ (stageResponse L p i)) :
    ∃ h ∈ retainedMixture L p i, h (initialSplits i) = g ∧ stageErasure L i h := by
  have lift (z : Prices k) (hz : z ∈ stageResponse L p i) :
      ∃ h ∈ retainedMixture L p i, h (initialSplits i) = z ∧ stageErasure L i h := by
    obtain ⟨h₁,h₂⟩ := hz
    obtain ⟨σ,q,hq,rfl⟩ := Set.mem_iUnion.mp h₁
    obtain ⟨π,hs,heq⟩ := sorted_response hq h₂
    have hm : priceEval p (splitGradient L i.val π q) = splitPressure L i.val p := by rw [heq,h₂]
    refine ⟨retainedScore L π q,?_,(retainedScore_initial ..).trans heq,he π hs q hq hm⟩
    exact subset_convexHull ℝ _ ⟨π,q,hs,hq,hm,rfl⟩
  obtain ⟨J,hJ,u,t,hu,_,ht,hs,eq⟩ := eq_pos_convex_span_of_mem_convexHull hg
  choose f hf hf₁ hf₂ using fun j : J => lift (u j) (hu (Set.mem_range_self j))
  refine ⟨∑ j, t j • f j,?_,?_,stageErasure.sum t ht hs hf₂⟩
  · exact (convex_convexHull ℝ _).sum_mem (fun j _ => (ht j).le) hs (fun j _ => hf j)
  simp only [Finset.sum_apply,Pi.smul_apply,hf₁]
  exact eq

end
end Rigidity
