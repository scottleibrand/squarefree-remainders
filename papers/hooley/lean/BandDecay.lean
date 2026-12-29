import BandMasks

/-! Vanishing of the integrated error using only the same finite pair estimate. -/
open Filter Topology MeasureTheory Set DeltaOrder
noncomputable section
namespace DeltaLimit.Width
variable {d : ℝ}

def cost (A : Cut d) (w R L : ℝ) (p : ℝ × ℝ) :=
  kernel p * (gap A w R L p.1 * gap A w R L p.2)

lemma cost_meas (A : Cut d) (w R L : ℝ) :
    AEStronglyMeasurable (cost A w R L) plane :=
  kernel_int.aestronglyMeasurable.mul
    (((gap_meas A w R L).comp measurable_fst).mul
     ((gap_meas A w R L).comp measurable_snd)).aestronglyMeasurable

lemma cost_bound (A : Cut d) (w R L : ℝ) (p : ℝ × ℝ) :
    ‖cost A w R L p‖ ≤ 16 * kernel p := by
  have hk : 0 ≤ kernel p := by unfold kernel; positivity
  have h1 := gap_nn A w R L p.1
  have h2 := gap_nn A w R L p.2
  unfold cost
  rw [Real.norm_of_nonneg (by positivity), mul_comm (16:ℝ)]
  exact mul_le_mul_of_nonneg_left (le_trans
    (mul_le_mul (gap_le _ _ _ _ _) (gap_le _ _ _ _ _) h2 (by norm_num)) (by norm_num)) hk

lemma cost_int (A : Cut d) (w R L : ℝ) : Integrable (cost A w R L) plane :=
  (kernel_int.const_mul 16).mono' (cost_meas _ _ _ _)
    (Eventually.of_forall (cost_bound A w R L))

theorem cost_decay (A : Cut d) (w : ℝ) :
    Tendsto (fun q => ∫ p, cost A w q.1 (Real.log q.2) p ∂plane) bands (𝓝 0) := by
  let f := fun q : ℝ × ℕ => cost A w q.1 (Real.log q.2)
  have h : Tendsto (fun q => ∫ p, f q p ∂plane) both (𝓝 (∫ _p, (0:ℝ) ∂plane)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => 16*kernel p)
      (Eventually.of_forall (fun _ => cost_meas _ _ _ _))
      (Eventually.of_forall (fun _ => Eventually.of_forall (cost_bound _ _ _ _)))
      (kernel_int.const_mul _) ?_
    filter_upwards with p
    simpa [f,cost] using ((gap_decay A w p.1).mul (gap_decay A w p.2)).const_mul (kernel p)
  rw [integral_zero] at h
  exact h.mono_left curry_le_prod

def diffFn (A : Cut d) (w R L : ℝ) (n : ℕ) (u : ℝ) :=
  ‖phi n L⁻¹ u‖ * gap A w R L u

lemma diff_nn (A : Cut d) (w R L : ℝ) (n : ℕ) (u : ℝ) :
    0 ≤ diffFn A w R L n u := mul_nonneg (norm_nonneg _) (gap_nn _ _ _ _ _)

lemma diff_int {A : Cut d} {R L : ℝ} (w : ℝ)
    (hL : 0 < L) (hR : R ≤ A.B*L) (n : ℕ) :
    Integrable (diffFn A w R L n) := by
  have hf : IntegrableOn (fun _ => (4:ℝ)) (Icc (-(A.B*L)) (A.B*L)) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  refine ((integrable_indicator_iff measurableSet_Icc).mpr hf).mono'
    (((phi_cont n L⁻¹).norm.measurable.mul (gap_meas A w R L)).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_of_nonneg (diff_nn _ _ _ _ _ _)]
  by_cases h : |u| ≤ A.B * L
  · rw [indicator_of_mem (show u ∈ Icc (-(A.B*L)) (A.B*L) from abs_le.mp h)]
    exact (mul_le_of_le_one_left (gap_nn _ _ _ _ _) (phi_unit _ _ _)).trans (gap_le _ _ _ _ _)
  · have h' : A.B < |u * L⁻¹| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hL),← div_eq_mul_inv]
      exact (lt_div_iff₀ hL).mpr (lt_of_not_ge h)
    rw [indicator_of_notMem (show u ∉ Icc (-(A.B*L)) (A.B*L) from fun hu => h (abs_le.mpr hu))]
    simp [diffFn,gap_off w hL hR h']


def pool (x : ℕ) (f : ℕ → ℝ) :=
  (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n * (f n)^2) / ((x:ℝ)*(Real.log x)^3)

lemma pool_nn {x : ℕ} (hx : 0 < Real.log x) (f : ℕ → ℝ) : 0 ≤ pool x f :=
  div_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (weight_nn n) (sq_nonneg _)) (by positivity)

def err (A : Cut d) (w R : ℝ) (x n : ℕ) :=
  ∫ u, diffFn A w R (Real.log x) n u

theorem err_decay (h : RawEstimate) (A : Cut d) (w : ℝ) :
    Tendsto (fun q => pool q.2 (err A w q.1 q.2)) bands (𝓝 0) := by
  obtain ⟨C,hC,hp⟩ := h A.B A.pos
  have ht := (cost_decay A w).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' ((admissible A.pos).mono (fun q hq => pool_nn hq.1 _)) ?_ ht
  filter_upwards [admissible A.pos] with ⟨R,x⟩ hh
  obtain ⟨hL,hR⟩ := hh
  change 0 < Real.log x at hL
  have hx := (Real.log_pos_iff (Nat.cast_nonneg x)).mp hL
  let L := Real.log x
  change 0 < L at hL
  change R ≤ A.B * L at hR
  let D := (x:ℝ)*L^3
  have hD : 0 < D := by unfold D; positivity
  refine (div_le_iff₀ hD).mpr ?_
  have bd (u v : ℝ) : (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n *
      (diffFn A w R L n u * diffFn A w R L n v)) ≤ C * D * cost A w R L (u,v) := by
    have hn : 0 ≤ C * D * cost A w R L (u,v) :=
      mul_nonneg (by positivity) (mul_nonneg (by unfold kernel; positivity)
        (mul_nonneg (gap_nn _ _ _ _ _) (gap_nn _ _ _ _ _)))
    by_cases hu : |u * L⁻¹| ≤ A.B
    · by_cases hv : |v * L⁻¹| ≤ A.B
      · have hm := mul_le_mul_of_nonneg_right (hp x hL u v hu hv)
          (mul_nonneg (gap_nn A w R L u) (gap_nn A w R L v))
        rw [cost,← mul_assoc]
        refine le_trans (le_of_eq ?_) hm
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold diffFn L
        ring
      · simpa [diffFn,gap_off w hL hR (lt_of_not_ge hv)] using hn
    · simpa [diffFn,gap_off w hL hR (lt_of_not_ge hu)] using hn
  refine (pairIntegral (diff_int w hL hR) ((cost_int A w R L).const_mul (C*D)) bd).trans_eq ?_
  rw [integral_const_mul]
  change _ = C * (∫ p, cost A w R L p ∂plane) * D
  ring

end DeltaLimit.Width
