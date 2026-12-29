import Payment
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

lemma signed_rows {n : ℝ} (hn : 0 < n) {l u : ℕ} (h : l ≤ u)
    {f : ℝ → ℝ} (i : IntegrableOn f (Ioo ((l:ℝ)/n) ((u:ℝ)/n))) (g : ℕ → ℝ)
    (b : ∀ j ∈ Finset.Ico l u, ∀ q ∈ cell n j, n*g j ≤ f q) :
    ∑ j ∈ Finset.Ico l u, g j ≤ ∫ q in Ioo ((l:ℝ)/n) ((u:ℝ)/n), f q := by
  induction u, h using Nat.le_induction with
  | base => simp
  | succ u hu ih =>
    have a : (l:ℝ)/n ≤ (u:ℝ)/n := by gcongr
    have c : (u:ℝ)/n ≤ ((u+1:ℕ):ℝ)/n := by gcongr; omega
    have x := i.mono_set (Ioo_subset_Ioo_right c)
    have y := i.mono_set (Ioo_subset_Ioo_left a)
    have z := ih x (fun j hj => b j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1,Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩))
    have w := b u (Finset.mem_Ico.mpr ⟨hu,Nat.lt_succ_self _⟩)
    have e : g u ≤ ∫ q in Ioo ((u:ℝ)/n) ((u+1:ℕ)/n), f q := by
      have z' : ∀ q ∈ Ioo ((u:ℝ)/n) ((u+1:ℕ)/n), n*g u ≤ f q := by
        simpa only [cell,Nat.cast_add,Nat.cast_one] using w
      have v := integral_mono_ae (integrable_const (n*g u)) y
        ((ae_restrict_mem measurableSet_Ioo).mono z')
      rw [setIntegral_const,Real.volume_real_Ioo_of_le c,smul_eq_mul] at v
      push_cast at v ⊢
      convert v using 1
      field_simp; ring
    rw [Finset.sum_Ico_succ_top hu]
    refine le_trans (add_le_add z e) (le_of_eq ?_)
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le a,
      ← intervalIntegral.integral_of_le c,← intervalIntegral.integral_of_le (a.trans c)]
    exact intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le a).mpr x)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le c).mpr y)

def comp (p : ℝ) := (pairDomain p).indicator (compensation p)

lemma pair_box {p : ℝ} (hp : p ∈ Ioo (3/8:ℝ) 1) :
    pairDomain p ⊆ Ioo (1/4:ℝ) (5/8) := by
  rintro q ⟨h,_,e⟩
  refine ⟨?_,by linarith [hp.1]⟩
  rcases h with a|a
  · change p < q at a; linarith [hp.1]
  have b := a.2.2
  linarith [a.1]

lemma comp_int {p : ℝ} (hp : p ∈ Ioo (3/8:ℝ) 1) :
    IntegrableOn (comp p) (Ioo (1/4:ℝ) (5/8)) ∧
    (∫ q in Ioo (1/4:ℝ) (5/8), comp p q) =
      ∫ q in pairDomain p, compensation p q := by
  have m : MeasurableSet (pairDomain p) :=
    (measurableSet_Ioi.union (switch_meas p)).inter measurableSet_Ioo
  have i : IntegrableOn (compensation p) (Ioo (1/4:ℝ) (5/8)) := by
    have c : ContinuousOn (compensation p) (Icc (1/4:ℝ) (5/8)) := by
      unfold compensation
      apply ContinuousOn.div (by fun_prop) continuousOn_id
      intro x hx
      change x ≠ 0
      linarith [hx.1]
    exact c.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  refine ⟨i.indicator m,?_⟩
  rw [comp,integral_indicator m,Measure.restrict_restrict m,
    inter_eq_self_of_subset_left (pair_box hp)]

#print axioms signed_rows
#print axioms comp_int
end Peaks
