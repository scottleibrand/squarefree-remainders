import Cells
open MeasureTheory Set Filter Topology
noncomputable section
namespace PeakUpper

structure Tile where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  H : ℝ
  ha : 0 ≤ a
  hc : 0 ≤ c
  hab : a ≤ b
  hcd : c ≤ d
  hp : 0 < H
  check : 1 ≤ H ∨ num b d (max (b-c) (d-a)) ≤ H^324*den a c

def Tile.rect (r : Tile) := Icc r.a r.b ×ˢ Icc r.c r.d
def Tile.cost (r : Tile) := r.H*(r.b-r.a)*(r.d-r.c)
def Tile.fn (r : Tile) := r.rect.indicator (fun _ => r.H)
lemma Tile.ms (r : Tile) : MeasurableSet r.rect := measurableSet_Icc.prod measurableSet_Icc
lemma Tile.nn (r : Tile) (p : Pt) : 0 ≤ r.fn p := indicator_nonneg (fun _ _ => r.hp.le) p
lemma Tile.hi (r : Tile) : Integrable r.fn plane := by
  apply IntegrableOn.integrable_indicator _ r.ms
  exact integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne

lemma Tile.value (r : Tile) : (∫ p, r.fn p ∂plane) = r.cost := by
  unfold fn
  rw [integral_indicator r.ms,setIntegral_const,smul_eq_mul]
  unfold rect plane Measure.real
  rw [Measure.prod_prod,ENNReal.toReal_mul,Real.volume_Icc,Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr r.hab),ENNReal.toReal_ofReal (sub_nonneg.mpr r.hcd)]
  unfold cost
  ring

structure Certificate where
  n : ℕ
  tile : Fin n → Tile
  cover : ∀ p ∈ box, ∃ i, p ∈ (tile i).rect
  budget : (∑ i, (tile i).cost) ≤ compact

theorem Certificate.bound (s : Certificate) : (∫ p in box, price p ∂plane) ≤ compact := by
  rw [← integral_indicator (show MeasurableSet box from measurableSet_Icc.prod measurableSet_Icc)]
  let f := fun p => ∑ i, (s.tile i).fn p
  have hi : Integrable f plane := integrable_finsetSum _ fun i _ => (s.tile i).hi
  have hv : (∫ p, f p ∂plane) ≤ compact := by
    unfold f
    rw [integral_finsetSum _ fun i _ => (s.tile i).hi]
    simp_rw [Tile.value]
    exact s.budget
  refine le_trans (integral_mono_of_nonneg ?_ hi ?_) hv
  · exact Filter.Eventually.of_forall fun p => indicator_nonneg (fun _ _ => cap_nn _) p
  filter_upwards with p
  by_cases hp : p ∈ box
  · rw [indicator_of_mem hp]
    obtain ⟨i,h⟩ := s.cover p hp
    have z : (s.tile i).fn p ≤ f p := Finset.single_le_sum
      (f := fun j => (s.tile j).fn p) (fun j _ => (s.tile j).nn p) (Finset.mem_univ i)
    simp only [Tile.fn,indicator_of_mem h] at z
    exact (cell (s.tile i).ha (s.tile i).hc h.1 h.2 (s.tile i).hp (s.tile i).check).trans z
  rw [indicator_of_notMem hp]
  exact Finset.sum_nonneg fun i _ => (s.tile i).nn p

theorem Certificate.result (s : Certificate) :
    ∃ c : ℝ, c < 2.71 ∧ ∀ w : ℝ, 0 < w → Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        (⨆ a : ℝ, (↑(n.divisors.filter fun d : ℕ =>
          Real.log d ∈ Ioc a (a + w)).card : ℝ)) ^ 2) /
            (x * Real.log x)) atTop (𝓝 (w ^ 2 * c)) :=
  square_reduction s.bound

#print axioms Certificate.result
end PeakUpper
