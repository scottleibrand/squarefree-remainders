import Rigidity.LowerQuantPair

namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k : ℕ} {L : SplitRows k} {p : Prices k} {i : Fin k}
  {μ : DelayCell k → ℝ} {h : DelayScores k} {w : Fin k → ℝ} {B : SplitSet k}

def localScoreBounds (L : SplitRows k) (A : SplitSet k) (v : Slot k) (r : ℝ) :=
  (splitBottom L v A → 1039/1000 ≤ r ∧ r ≤ 11/10) ∧
  (¬splitBottom L v A → r ≤ 9/10) ∧ r ≤ lowerPairLimit L A v

theorem localScoreBounds_mixture {J : Type} [Fintype J] {t f : J → ℝ}
    {v : Slot k} (ht : ∀ j, 0 ≤ t j) (hs : ∑ j, t j = 1)
    (hh : ∀ j, 0 < t j → localScoreBounds L B v (f j)) :
    localScoreBounds L B v (∑ j, t j * f j) := by
  have lo (x : ℝ) (hl : ∀ j, 0 < t j → x ≤ f j) : x ≤ ∑ j, t j * f j := by
    calc
      _ = ∑ j, t j * x := by rw [← sum_mul,hs,one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        rcases (ht j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hl j h) h.le
  have hi (x : ℝ) (hl : ∀ j, 0 < t j → f j ≤ x) : (∑ j, t j * f j) ≤ x := by
    calc
      _ ≤ ∑ j, t j * x := by
        refine sum_le_sum fun j _ => ?_
        rcases (ht j).eq_or_lt with h|h
        · simp [← h]
        exact mul_le_mul_of_nonneg_left (hl j h) h.le
      _ = _ := by rw [← sum_mul,hs,one_mul]
  exact ⟨fun hb => ⟨lo _ fun j hj => ((hh j hj).1 hb).1, hi _ fun j hj => ((hh j hj).1 hb).2⟩,
    fun hb => hi _ fun j hj => (hh j hj).2.1 hb, hi _ fun j hj => (hh j hj).2.2⟩

theorem localScoreBounds_of_retained (hc : canonicalRows L) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (ha : legalSplits L i B) {v : Slot k} (hv : v ∈ B)
    {f : SplitSet k → Prices k} (hf : f ∈ retainedMixture L p i) :
    localScoreBounds L B v (f B v) := by
  obtain ⟨J,hJ,u,t,hu,_,ht,hs,eq⟩ := eq_pos_convex_span_of_mem_convexHull hf
  rw [← eq]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine localScoreBounds_mixture (f := fun j => u j B v) (fun j => (ht j).le) hs ?_
  intro j _
  obtain ⟨τ,q,ht,hq,hm,e⟩ := hu (Set.mem_range_self j)
  rw [e]
  have hl := optimalBranches_proof k L hc p hp hpos i τ ht q hq hm B ha
  have hτ (a b) (hab : splitAncestor L a b) : τ a < τ b :=
    ht a b (by linarith [hpos a,hp.2 a b hab])
  refine ⟨?_,?_,lower_pair_score hc hv hq.1 hτ hl⟩
  · intro hb
    obtain ⟨hl,hu,_⟩ := bottom_score ha hb hv hq.1 (hl v hv)
    constructor <;> linarith [log_two_gt_d9,log_three_lt_d9]
  intro hnb
  unfold splitBottom at hnb
  push Not at hnb
  obtain ⟨w,hw,hd⟩ := hnb
  have := internal_score hd.1 hw hv hq.1 hτ hl
  linarith [log_two_lt_d9,log_three_lt_d9]

theorem localScoreBounds_of_group (hc : canonicalRows L) (hp : p ∈ conePrices L)
    (hpos : ∀ i, 0 < p i) (hμ : delayWeights L w μ) (hg : ∀ i, h i ∈ retainedMixture L p i)
    (hb : liveGroup μ B) {v : Slot k} (hv : v ∈ B) :
    localScoreBounds L B v (groupScore μ h B v) := by
  have hw := live_weight hμ hb
  let t (i : Fin k) := μ (i,B) / groupWeight μ B
  have hs : ∑ i, t i = 1 := by
    unfold t
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact div_self hw.ne'
  have he : groupScore μ h B v = ∑ i, t i * h i B v := by
    unfold t groupScore
    simp only [div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [he]
  refine localScoreBounds_mixture (f := fun i => h i B v)
    (fun i => div_nonneg (hμ.1 (i,B)) hw.le) hs ?_
  intro i hi
  have h' : 0 < μ (i,B) := by simpa using (lt_div_iff₀ hw).mp hi
  exact localScoreBounds_of_retained hc hp hpos (hμ.2.2.1 _ h') hv (hg i)

end
end Rigidity
