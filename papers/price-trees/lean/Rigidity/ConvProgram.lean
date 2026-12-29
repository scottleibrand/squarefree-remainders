import Rigidity.ConvOptimizer
import Rigidity.PressureAnalysis

/-! Application of the finite game to the actual pressure support.
Flow is charged only on immediate parent-child edges. -/
namespace Rigidity
open Finset
open scoped Classical
noncomputable section

variable {k : ℕ}

def directSplit (L : SplitRows k) (i j : Slot k) :=
  splitAncestor L i j ∧ ¬ ∃ u, splitAncestor L i u ∧ splitAncestor L u j

private theorem ancestor_price {L : SplitRows k} {p : Prices k}
    (hp : p ∈ flowPrices (directSplit L) (7/5)) (i j : Slot k) (ha : splitAncestor L i j) :
    7/5 * p i ≤ p j := by
  by_cases he : directSplit L i j
  · exact hp.2 i j he
  obtain ⟨u,h1,h2⟩ : ∃ u, splitAncestor L i u ∧ splitAncestor L u j := by
    by_contra h; exact he ⟨ha,h⟩
  have hl := ancestor_price hp i u h1
  have hr := ancestor_price hp u j h2
  linarith [hp.1.1 u]
termination_by j.val - i.val
decreasing_by
  all_goals
    have h1' : i.val < u.val := h1.1
    have h2' : u.val < j.val := h2.1
    omega

theorem flowPrices_eq (L : SplitRows k) : flowPrices (directSplit L) (7/5) = conePrices L := by
  ext p
  exact ⟨fun h => ⟨h.1,ancestor_price h⟩,fun h => ⟨h.1,fun i j he => h.2 i j he.1⟩⟩

def stageResponse (L : SplitRows k) (p : Prices k) (i : Fin k) : Set (Prices k) :=
  {g ∈ gradientSet L i.val | priceEval p g = splitPressure L i.val p}

def splitGain (w : Fin k → ℝ) (b : ℝ) (g : Fin k → Prices k) (v : Slot k) :=
  ∑ i, w i * g i v - splitTime w b v

def stagedLaws (L : SplitRows k) : Set (Fin k → Prices k) :=
  Set.univ.pi (fun i => gradientSet L i.val)

private theorem splitGain_eval (w : Fin k → ℝ) (b : ℝ) (g : Fin k → Prices k) (p : Prices k) :
    priceEval p (splitGain w b g) =
      ∑ i : Fin k, w i * priceEval p (g i) - ∑ v, p v * splitTime w b v := by
  simp only [priceEval,splitGain,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

private theorem maximal_laws (L : SplitRows k) (p : Prices k) :
    ∃ g : Fin k → Prices k, ∀ i, g i ∈ stageResponse L p i := by
  choose g hg he using fun i : Fin k => splitPressure_max L i.val p
  exact ⟨g,fun i => ⟨hg i,(he i).symm⟩⟩

private theorem optimal_stages {L : SplitRows k} {p : Prices k} {w : Fin k → ℝ} {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) {z : Prices k}
    (hz : z ∈ {h ∈ splitGain w b '' stagedLaws L |
            ∀ q ∈ splitGain w b '' stagedLaws L, priceEval p q ≤ priceEval p h}) :
    ∃ g : Fin k → Prices k, (∀ i, g i ∈ stageResponse L p i) ∧ splitGain w b g = z := by
  obtain ⟨⟨g,hg,rfl⟩,hm⟩ := hz
  obtain ⟨f,hf⟩ := maximal_laws L p
  have hfg := hm _ ⟨f, fun i _ => (hf i).1, rfl⟩
  rw [splitGain_eval,splitGain_eval] at hfg
  have hu (i : Fin k) (_ : i ∈ univ) : w i * priceEval p (g i) ≤ w i * priceEval p (f i) := by
    rw [(hf i).2]
    exact mul_le_mul_of_nonneg_left (splitPressure_support L _ _ (hg i trivial)) (hw i)
  have hs := (sum_eq_sum_iff_of_le hu).mp (le_antisymm (sum_le_sum hu) (by linarith))
  refine ⟨fun i => if w i = 0 then f i else g i,?_,?_⟩
  · intro i; dsimp only; split
    · exact hf i
    · exact ⟨hg i trivial,(mul_left_cancel₀ ‹_› (hs i (mem_univ i))).trans (hf i).2⟩
  · ext v
    unfold splitGain
    congr 1
    refine sum_congr rfl fun i _ => ?_
    by_cases h : w i = 0 <;> simp [h]


private theorem mix_stages {L : SplitRows k} {p : Prices k} {w : Fin k → ℝ} {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) {z : Prices k}
    (hz : z ∈ convexHull ℝ {h ∈ splitGain w b '' stagedLaws L |
            ∀ q ∈ splitGain w b '' stagedLaws L, priceEval p q ≤ priceEval p h}) :
    ∃ g : Fin k → Prices k, (∀ i, g i ∈ convexHull ℝ (stageResponse L p i)) ∧
      splitGain w b g = z := by
  obtain ⟨J,hJ,u,t,hu,_,ht,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull hz
  choose f hf hfu using fun j : J => optimal_stages hw (hu (Set.mem_range_self (f := u) j))
  refine ⟨fun i => ∑ j, t j • f j i,fun i =>
    (convex_convexHull ℝ _).sum_mem (fun j _ => (ht j).le) hs
      (fun j _ => subset_convexHull ℝ _ (hf j i)),?_⟩
  rw [← he]
  ext v
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hfu, splitGain, mul_sub,sum_sub_distrib]
  rw [← sum_mul,hs,one_mul]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def splitMargin (L : SplitRows k) (w : Fin k → ℝ) (b δ : ℝ) :=
  ∀ p ∈ conePrices L,
    δ + ∑ v, p v * splitTime w b v ≤ ∑ i : Fin k, w i * splitPressure L i.val p

def pricePlan (L : SplitRows k) (w : Fin k → ℝ) (b : ℝ) :=
  ∃ p ∈ conePrices L, (∀ i, 0 < p i) ∧
    ∃ (g : Fin k → Prices k), (∀ i, g i ∈ convexHull ℝ (stageResponse L p i)) ∧
    ∃ f : Slot k → Slot k → ℝ, flowValid (directSplit L) f ∧
      ∀ i, 0 < splitGain w b g i + flowGain (7/5) f i

theorem pricePlan_of_margin {L : SplitRows k} {w : Fin k → ℝ} {b δ : ℝ}
    (hz : ∃ p ∈ conePrices L, ∀ i, 0 < p i)
    (hw : ∀ i, 0 ≤ w i) (hd : 0 < δ) (hm : splitMargin L w b δ) :
    pricePlan L w b := by
  have hk : IsCompact (splitGain w b '' stagedLaws L) := by
    have hk : IsCompact (stagedLaws L) := isCompact_univ_pi fun i : Fin k => gradientSet_compact L i.val
    apply hk.image
    apply continuous_pi
    intro v
    change Continuous fun g : Fin k → Prices k => (∑ i, w i * g i v) - splitTime w b v
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul
      ((continuous_apply v).comp (continuous_apply i))).sub continuous_const
  rw [← flowPrices_eq] at hz
  have hgap (p : Prices k) (hp : p ∈ flowPrices (directSplit L) (7/5)) (_ : ∀ i, 0 < p i) :
      ∃ z ∈ splitGain w b '' stagedLaws L, δ ≤ priceEval p z := by
    obtain ⟨g,hg⟩ := maximal_laws L p
    refine ⟨_,⟨g,fun i _ => (hg i).1,rfl⟩,?_⟩
    rw [splitGain_eval]
    simp_rw [fun i => (hg i).2]
    rw [flowPrices_eq] at hp
    exact le_sub_iff_add_le.mpr (hm p hp)
  obtain ⟨p,hp,hpos,z,hz,f,hf,hd⟩ := optimal_flow hk hd hz hgap
  obtain ⟨g,hg,rfl⟩ := mix_stages hw hz
  rw [flowPrices_eq] at hp
  exact ⟨p,hp,hpos,g,hg,f,hf,hd⟩

end
end Rigidity
