import PrimeMoments

/-! The moment recursion already contains the GEM(4) fixed point.
Adjoining a degree-one mark leaves the limiting coefficient unchanged. -/
open Finset Filter Topology
noncomputable section
namespace PrimeLogs
open DeltaLimit

lemma constant_empty : constant [] = 1 := rfl

theorem constant_succ (k : ℕ) {J : List ℕ} (hJ : Positive J) :
    constant ((k+1)::J) = 4 * splits (rate constant) k J [] := by
  have t := expand_mean (depth:=J.length) (c:=constant) (fun R _ hr => constant_mean R hr)
    k hJ (R:=[]) (by simp [Positive]) (by simp)
  rw [List.sum_nil,Nat.add_zero] at t
  have e := recover_mark hJ t
  have u := constant_mean ((k+1)::J) (positive_cons.mpr ⟨by omega,hJ⟩)
  have h := tendsto_nhds_unique u e
  rw [← mul_div_assoc,div_left_inj' (by positivity : Real.pi^2 ≠ 0)] at h
  exact h

theorem constant_reverse {J : List ℕ} (hJ : Positive J) : constant J.reverse = constant J := by
  have e := primeMoment_value J.reverse (by simpa [Positive] using hJ)
  rw [show (fun x : ℕ => (∑ n ∈ Icc 1 x, weight (fun _ => 1) n *
        (J.reverse.map (primeMoment n x)).prod) / total (fun _ => 1) x) =
      (fun x : ℕ => (∑ n ∈ Icc 1 x, weight (fun _ => 1) n *
        (J.map (primeMoment n x)).prod) / total (fun _ => 1) x)
        by simp only [List.map_reverse,List.prod_reverse]] at e
  exact tendsto_nhds_unique e (primeMoment_value J hJ)

lemma weight_T (n : ℕ) : weight (fun _ => 1) n = T n := by
  simp only [weight,tau,T_apply,one_mul]

lemma moment_unit {x n : ℕ} (hx : 1 < x) (hn : n ∈ Icc 1 x) {j : ℕ} (hj : 1 ≤ j) :
    primeMoment n x j ∈ Set.Icc (0:ℝ) 1 := by
  have hx1 : (1:ℝ) < x := by exact_mod_cast hx
  have hl := Real.log_pos hx1
  rw [primeMoment_eq]
  refine ⟨div_nonneg (P_nn _ _) (by positivity),(div_le_one (by positivity)).mpr ?_⟩
  apply (P_bound n hj).trans
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  exact pow_le_pow_left₀ (Real.log_natCast_nonneg _)
    (Real.log_le_log (by exact_mod_cast (show 0 < n from h1)) (by exact_mod_cast h2)) _

lemma product_unit {x n : ℕ} (hx : 1 < x) (hn : n ∈ Icc 1 x) {J : List ℕ} (hJ : Positive J) :
    (J.map (primeMoment n x)).prod ∈ Set.Icc (0:ℝ) 1 := by
  induction J with
  | nil => simp
  | cons j J ih =>
    obtain ⟨hj,hJ⟩ := positive_cons.mp hJ
    have hu := moment_unit hx hn hj
    rw [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg hu.1 (ih hJ).1,(mul_le_of_le_one_left (ih hJ).1 hu.2).trans (ih hJ).2⟩

lemma augment {x : ℕ} (hx : 1 < x) {J : List ℕ} (hJ : Positive J) :
    let A := fun K : List ℕ => (∑ n ∈ Icc 1 x,
      weight (fun _ => 1) n * (K.map (primeMoment n x)).prod) / total (fun _ => 1) x
    A J - A (1::J) ∈ Set.Icc (0:ℝ) (1-A [1]) := by
  intro A
  have ht := zero_lt_one.trans_le (total_ge_one hx.le)
  unfold A
  rw [← sub_div]
  constructor
  · apply div_nonneg _ ht.le
    rw [← sum_sub_distrib]
    refine sum_nonneg fun n hn => ?_
    rw [← mul_sub, List.map_cons,List.prod_cons, weight_T]
    exact mul_nonneg (T_nn _) (sub_nonneg.mpr (mul_le_of_le_one_left (product_unit hx hn hJ).1
      (moment_unit hx hn le_rfl).2))
  rw [one_sub_div ht.ne',div_le_div_iff_of_pos_right ht]
  rw [total,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun n hn => ?_
  simp only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one]
  rw [← mul_sub, ← one_sub_mul,← mul_one_sub,weight_T]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (sub_nonneg.mpr (moment_unit hx hn le_rfl).2)
      (product_unit hx hn hJ).2) (T_nn _)

theorem constant_augment {J : List ℕ} (hJ : Positive J) :
    constant (1::J) = constant J := by
  have h := (primeMoment_value J hJ).sub
    (primeMoment_value (1::J) (positive_cons.mpr ⟨le_rfl,hJ⟩))
  have u := primeMoment_one.const_sub 1
  rw [sub_self] at u
  have l := ge_of_tendsto h (by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
    exact (augment hx hJ).1 : ∀ᶠ _ in atTop, _)
  have r := le_of_tendsto_of_tendsto h u (by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with x hx
    exact (augment hx hJ).2)
  linarith

theorem constant_fixed {J : List ℕ} (hJ : Positive J) :
    constant J = 4 * splits (rate constant) 0 J [] :=
  (constant_augment hJ).symm.trans (constant_succ 0 hJ)

#print axioms constant_succ
#print axioms constant_fixed

end PrimeLogs
