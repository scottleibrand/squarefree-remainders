import DyadicJensen

/-! The half-weight exact component and the comparison for every convex statistic. -/
namespace DyadicEdge
open BinaryLayer hiding block
open Finset Representation Spread PowerStatement JointStatement
open ScreenStatement DyadicStatement DyadicLaw TerminalStatement
open Filter
open scoped Topology
open scoped Classical
noncomputable section
variable {h k B i j n t a r m T : ℕ} {s : Finset ℕ} {η δ : ℝ}
variable {f : ℝ → ℝ} {L : ℝ} {x y : ℕ}

lemma increases (cy : cycle B T) (ok : good f L) (r : ℕ) (p : 0 < m) :
    lowerModel B T r f / 2 ≤ upperModel B T r m f := by
  have a : lowerModel B T r f / 2 = upperModel B T r 1 f := by
    simp [upperModel,one]
  rw [a,upperModel,upperModel]
  apply sum_le_sum_of_subset_of_nonneg (range_mono p)
  exact fun i _ _ => div_nonneg (length_unit cy ok (Nat.succ_pos i) r).1 (by positivity)

def loss (B T r : ℕ) (f : ℝ → ℝ) (i : ℕ) :=
  (lowerModel B T r f - atLength B T r (i+1) f) / 2^(i+1)

lemma difference (B T r m : ℕ) (f : ℝ → ℝ) :
    lowerModel B T r f - upperModel B T r m f =
    lowerModel B T r f / 2^m + ∑ i ∈ range m, loss B T r f i := by
  unfold upperModel
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ,← sub_sub,ih,loss,pow_succ]
    ring

lemma contract (cy : cycle B T) (ok : good f L) (cf : ConvexOn ℝ (Set.Icc 0 1) f)
    (r m : ℕ) : upperModel B T r m f ≤ lowerModel B T r f := by
  rw [← sub_nonneg,difference]
  exact add_nonneg (div_nonneg (lower_unit cy ok r).1 (by positivity))
    (sum_nonneg fun i _ => div_nonneg (sub_nonneg.mpr (jensen cy cf r (Nat.succ_pos i)))
      (by positivity))

lemma strict_term (cy : cycle B T) (ok : good f L) (cf : ConvexOn ℝ (Set.Icc 0 1) f)
    (r : ℕ) (le : 2 ≤ m) :
    (lowerModel B T r f - atLength B T r 2 f)/4 ≤
      lowerModel B T r f - upperModel B T r m f := by
  rw [difference]
  have a : (lowerModel B T r f - atLength B T r 2 f)/4 = loss B T r f 1 := by
    norm_num [loss]
  rw [a]
  exact le_add_of_nonneg_of_le (div_nonneg (lower_unit cy ok r).1 (by positivity))
    (single_le_sum (f:=loss B T r f) (fun i _ => div_nonneg
      (sub_nonneg.mpr (jensen cy cf r (Nat.succ_pos i))) (by positivity))
        (mem_range.mpr le))

theorem order : DyadicLaw.compare := by
  intro r rp f L ok
  obtain ⟨a,b,law,c⟩ := exist ok rp
  have l := limits c
  refine ⟨a,b,law,c,?_,fun cf => ?_⟩
  · exact le_of_tendsto_of_tendsto ((l.1).div_const 2) l.2
      ((eventually_ge_atTop 1).mono (fun n h => increases (common_cycle n) ok r h))
  exact le_of_tendsto_of_tendsto l.2 l.1
    (Eventually.of_forall fun n => contract (common_cycle n) ok cf r n)

#print axioms order

end
end DyadicEdge
