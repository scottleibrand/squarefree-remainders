import Rigidity.SharpMoveShape
import Rigidity.SharpBetaDeleteSuper
import Rigidity.SharpBetaDelete

/-! Every ancestral test supported away from moved slots is unchanged,
including its optimization over all bit laws. Reinsert moved slots one
at a time, never deleting their new parents. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w v u i j : Slot k}
  {p : Prices k} {A : SplitSet k} {τ : Equiv.Perm (Slot k)}

theorem sharpRows_cone (hc : canonicalRows L) (hp : lowerCone L p) :
    lowerCone (sharpRows L hc) (sharpAdjusted L p) := by
  constructor
  · intro w
    by_cases h : ∃ v u, sharpMove L w v u
    · obtain ⟨v,u,h⟩ := h
      rw [sharpAdjusted_move p h]
      exact mul_pos (lt_of_lt_of_le (by norm_num) sharpMove_floor) (hp.1 _)
    rw [sharpAdjusted_retain p h]
    exact hp.1 _
  intro i w hw
  rw [sharpAdjusted_retain p (sharpRows_retained hw)]
  by_cases h : ∃ v u, sharpMove L w v u
  · obtain ⟨v,u,h⟩ := h
    rw [sharpAdjusted_move p h]
    have e := mul_le_mul_of_nonneg_right sharpMove_floor (hp.1 u).le
    rcases (sharpRows_move hc h).mp hw with rfl|he
    · exact e
    linarith [hp.2 _ _ he,hp.1 u]
  rw [sharpAdjusted_retain p h]
  exact hp.2 _ _ ((sharpRows_keep hc h).mp hw)

theorem sharpRows_score (hc : canonicalRows L) (p : Prices k)
    (h : ∀ i ∈ A, ¬ ∃ v u, sharpMove L i v u) (τ : Equiv.Perm (Slot k))
    (μ : BitColumn k → ℝ) :
    priceEval (sharpAdjusted L p) (retainedScore (sharpRows L hc) τ μ A) =
      priceEval p (retainedScore L τ μ A) := by
  let M := sharpRows L hc
  have he (i : Slot k) (hi : i ∈ A) (x : BitColumn k) :
      splitLetter M i x = splitLetter L i x := by
    change liftBits x (L.right i) - liftBits x (sharpLanding L i) = _
    rw [sharpLanding_keep (h i hi)]
    rfl
  have hf (i : Slot k) : keptHistory M τ A i = keptHistory L τ A i := by
    funext x y
    apply propext
    constructor
    · intro e j hj hlt
      rw [←he _ hj x,←he _ hj y]
      exact e j hj hlt
    intro e j hj hlt
    rw [he _ hj,he _ hj]
    exact e j hj hlt
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · rw [sharpAdjusted_retain _ (h _ hi)]
    congr 1
    unfold retainedScore
    simp only [ite_eq_left hi]
    change partitionEntropy μ (fun x y => splitLetter M i x = splitLetter M i y ∧
      keptHistory M τ A i x y) - partitionEntropy μ (keptHistory M τ A i) = _
    rw [hf]
    simp only [he i hi]
    rfl
  simp [retainedScore,hi]

theorem sharpRows_surplus (hc : canonicalRows L) (p : Prices k)
    (h : ∀ i ∈ A, ¬ ∃ v u, sharpMove L i v u) :
    lowerSurplus (sharpRows L hc) A (sharpAdjusted L p) = lowerSurplus L A p := by
  have e : ∑ i ∈ A, sharpAdjusted L p i = ∑ i ∈ A, p i :=
    sum_congr rfl fun i hi => sharpAdjusted_retain p (h i hi)
  unfold lowerSurplus lowerPress
  simp_rw [e,sharpRows_score hc p h]

/-- Single analytic input for the simultaneous discrete operation. -/
def sharpMoveInsertion (k : ℕ) : Prop :=
  ∀ {L : SplitRows k}, canonicalRows L → ∀ {p : Prices k}, lowerCone L p →
  ∀ {A : SplitSet k}, lowerIdeal L A → ∀ {w}, lowerIdeal L (insert w A) → w ∉ A →
  ∀ {v}, directSplit L v w → p w = sharpU * p v →
    lowerSurplus L A p ≤ lowerSurplus L (insert w A) p

theorem sharpRows_super (hc : canonicalRows L) (hp : lowerCone L p) (hs : sharpSuper L p)
    (hi : sharpMoveInsertion k) : sharpSuper (sharpRows L hc) (sharpAdjusted L p) := by
  intro A ha hne
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : ∃ w ∈ A, ∃ v u, sharpMove L w v u
    · obtain ⟨w,hw,v,u,h⟩ := he
      have hd := sharpRows_parent hc h
      have ho : lowerIdeal (sharpRows L hc) (A.erase w) := by
        intro i j hij hj
        refine mem_erase.mpr ⟨?_,ha _ _ hij (mem_erase.mp hj).2⟩
        rintro rfl
        exact sharpRows_retained hij ⟨v,u,h⟩
      have hb : (A.erase w).Nonempty :=
        ⟨u,mem_erase.mpr ⟨hd.1.1.ne, ha _ _ hd.1 hw⟩⟩
      apply le_trans (ih _ (erase_ssubset hw) ho hb)
      have g := hi (sharpRows_canonical hc) (sharpRows_cone hc hp) ho
        (by rw [insert_erase hw]; exact ha) (notMem_erase w A) hd
        (by rw [sharpAdjusted_move p h,sharpAdjusted_retain p (sharpMove_kept h.2.2.1.1)])
      rwa [insert_erase hw] at g
    have h : ∀ i ∈ A, ¬ ∃ v u, sharpMove L i v u := fun i hi g => he ⟨i,hi,g⟩
    rw [sharpRows_surplus hc p h]
    exact hs _ (fun i j e hj => ha i j ((sharpRows_keep hc (h j hj)).mpr e) hj) hne

theorem sharpMove_from_insertion (hk : 2 ≤ k) (hc : canonicalRows L)
    (h : SharpSeries L τ p) (hi : sharpMoveInsertion k) :
    (∀ v, 0 < sharpAdjusted L p v) ∧ 1/(1 + ∑ v, sharpAdjusted L p v) ≤ beta k := by
  have hq := sharpRows_cone hc h.cone
  exact ⟨hq.1,sharpSuper_beta hk (sharpRows_canonical hc) hq
    (sharpRows_super hc h.cone (h.super hk hc) hi)⟩

end
end Rigidity
