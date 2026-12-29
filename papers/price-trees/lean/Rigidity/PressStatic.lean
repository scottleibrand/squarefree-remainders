import Rigidity.PressPartition
import Rigidity.PressureGame

/-! Reduce pressure upper bounds to one finite stage. The only remaining
comparison is for a genuinely dependent tree and strictly positive prices.
The law and the space are independent of any flag or threshold. -/
namespace Rigidity
open Finset Module Real
open scoped Classical
noncomputable section
variable {k r : ℕ} {b : ℝ} {F : EntropyFlag k r}

/-- Pointwise pressure bounds need neither the generation nor the
separation assumptions used to extract and charge the original tree. -/
structure PressSection (L : SplitRows k) (n : ℕ) (V : RowSpace k) : Prop where
  tree : canonicalRows L
  upper : V ≤ rowSpace L n

theorem pressSection (P : PressLayout F) (hk : 2 ≤ k) (q : Fin (r+1)) :
    PressSection P.L (pressAt P hk q).val (F.V q) where
  tree := P.inside
  upper := pressLayout_le P hk q

def pressDependent (L : SplitRows k) (V : RowSpace k) : Prop :=
  ∃ i, pressCommon L V univ i ≠ V

def PressCuts.actual {p : Prices k} (C : PressCuts p)
    (L : SplitRows k) (V : RowSpace k) (μ : BitColumn k → ℝ) (i : Slot k) :=
  p i * pressIncrement L V μ i - C.loss L V μ i

def pressForkReserve (k : ℕ) : Prop :=
  ∀ (L : SplitRows k) (n : Fin k), 3 ≤ n.val →
    ∀ V, PressSection L n.val V → pressDependent L V →
    ∀ μ ∈ probVectors (BitColumn k), (∀ x, μ x ≠ 0 → liftBits x ∈ V) →
    ∀ p ∈ conePrices L, (∀ i, 0 < p i) → ∀ C : PressCuts p,
      (∑ i, C.actual L V μ i) ≤ splitPressure L n.val p

variable (P : PressLayout F) (hk : 2 ≤ k)

theorem pressPoint_positive (h : pressForkReserve k) (q : Fin (r+1))
    (p : Prices k) (hp : p ∈ conePrices P.L) (hpos : ∀ i, 0 < p i) (C : PressCuts p) :
    C.bill P.L (F.V q) (F.law q) ≤ splitPressure P.L (pressAt P hk q).val p := by
  rcases lt_or_ge (pressAt P hk q).val 3 with lt|ge
  · exact pressPoint_two P hk q C (by omega)
  by_cases hd : pressDependent P.L (F.V q)
  · have hs (x) (hx : F.law q x ≠ 0) : liftBits x ∈ F.V q :=
      by_contra fun hn => hx (F.supported q x hn)
    rw [pressBill_balance _ _ C (pressAt P hk q) P hp (F.total q) hs]
    exact h P.L _ ge _ (pressSection P hk q) hd _ ⟨F.nonneg q,F.total q⟩ hs p hp hpos C
  exact pressPoint_independent P hk q C fun i => by_contra fun hn => hd ⟨i,hn⟩

include hk in
theorem pressExtend {L : SplitRows k} {f g : Prices k → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p ∈ conePrices L, (∀ i, 0 < p i) → f p ≤ g p) :
    ∀ p ∈ conePrices L, f p ≤ g p := by
  intro p hp
  obtain ⟨q,hq,hpos⟩ := cone_positive L hk
  let u (t : ℝ) := t • q + (1-t) • p
  have hu : Continuous u := by unfold u; fun_prop
  have hz : u 0 = p := by simp [u]
  rw [←hz]
  apply le_of_tendsto_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) ((hf.comp hu).tendsto 0))
    (tendsto_nhdsWithin_of_tendsto_nhds ((hg.comp hu).tendsto 0))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show (0:ℝ) < 1 by norm_num))] with t ht ht1
  have ht' : 0 < t := ht
  have h1 : 0 ≤ 1-t := sub_nonneg.mpr (le_of_lt ht1)
  exact h (u t) (cone_convex L hq hp ht'.le h1 (by ring)) fun i =>
    add_pos_of_pos_of_nonneg (mul_pos ht' (hpos i)) (mul_nonneg h1 (hp.1.1 i))

include hk in
theorem pressureUpper_of_reserve (h : pressForkReserve k) : pressureUpper k := by
  intro r F b a hc ha
  obtain ⟨P⟩ := pressLayout_exists hk hc.2.2.1
  obtain ⟨q,hq,hs⟩ := ha
  refine ⟨P.L,pressDur P hk b,P.inside,⟨hc.1,hc.2.1.trans_le (F.timeRange _).2,
    pressDur_nonneg P hk hc.2.1,pressDur_total P hk b,?_⟩,fun i => ?_⟩
  · refine pressExtend hk (by fun_prop) ?_ ?_
    · exact continuous_finsetSum _ fun i _ =>
        continuous_const.mul (splitPressure_continuous P.L i.val)
    intro p hp hpos
    obtain ⟨C⟩ := pressCuts_exists hp.1.1
    simp_rw [pressDur_splitTime]
    rw [pressDur_apply P hk b (fun j => splitPressure P.L j.val p)]
    simp only [pressEmpty,mul_zero,zero_add]
    exact le_trans (pressBill_integrated P hc C) (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pressPoint_positive P hk h i p hp hpos C)
        (pressStage_nonneg hc.2.1 i))
  rw [pressDur_splitTime]
  exact hq.trans (F.descending.antitone (P.early _ _ hs))

end
end Rigidity
