import Height
/-! Direct second-moment comparison from a finite, unnormalized pair bound. -/
open DeltaLimit MeasureTheory Finset
noncomputable section
namespace DeltaOrder

def RawEstimate := ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 0 < Real.log x →
    ∀ u v : ℝ, |u * (Real.log x)⁻¹| ≤ B → |v * (Real.log x)⁻¹| ≤ B →
    (∑ n ∈ Finset.Icc 1 x, weight (fun _ => 1) n *
       (‖phi n (Real.log x)⁻¹ u‖ * ‖phi n (Real.log x)⁻¹ v‖)) ≤
       C * ((x:ℝ) * (Real.log x)^3) * kernel (u,v)

/-- Squaring an L¹ bound uses the full two-frequency product. -/
lemma pairIntegral {x : ℕ} {g : ℕ → ℝ → ℝ} {K : ℝ × ℝ → ℝ}
    (hg : ∀ n, Integrable (g n)) (hK : Integrable K plane)
    (hp : ∀ u v, (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * (g n u * g n v)) ≤ K (u,v)) :
    (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * (∫ u, g n u)^2) ≤ ∫ p, K p ∂plane := by
  let f (n : ℕ) (z : ℝ × ℝ) := weight (fun _ => 1) n * (g n z.1 * g n z.2)
  have hf (n : ℕ) (_ : n ∈ Icc 1 x) : Integrable (f n) plane :=
    ((hg n).mul_prod (hg n)).const_mul _
  have h := integral_mono (integrable_finsetSum _ hf) hK (fun p => hp p.1 p.2)
  rw [integral_finsetSum _ hf] at h
  refine le_trans (le_of_eq (sum_congr rfl (fun n _ => ?_))) h
  unfold f
  rw [integral_const_mul, integral_prod_mul, sq]

def bandFn {d : ℝ} (A : Cut d) (L : ℝ) (n : ℕ) (u : ℝ) :=
  phi n L⁻¹ u * A.J (u*L⁻¹)

lemma phi_cont (n : ℕ) (l : ℝ) : Continuous (phi n l) := by
  unfold phi phase wave
  fun_prop

lemma bandInt {d L : ℝ} (A : Cut d) (hL : 0 < L) (n : ℕ) :
    Integrable (bandFn A L n) := by
  have ct : Continuous (bandFn A L n) :=
    (phi_cont n _).mul (A.ct.comp (continuous_id.mul continuous_const))
  refine (A.int.norm.comp_mul_right' (inv_ne_zero hL.ne')).mono' ct.aestronglyMeasurable ?_
  filter_upwards with u
  rw [bandFn,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (phi_unit _ _ _)

lemma weight_nn (n) : 0 ≤ weight (fun _ => 1) n := by unfold weight; positivity

lemma bandPair {d L B : ℝ} {x : ℕ} (A : Cut d) {c : ℝ} (hc : 0 ≤ c)
    (hb : A.B ≤ B)
    (h : ∀ u v : ℝ, |u*L⁻¹| ≤ B → |v*L⁻¹| ≤ B →
      (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * (‖phi n L⁻¹ u‖ * ‖phi n L⁻¹ v‖)) ≤
        c * kernel (u,v)) (u v : ℝ) :
    (∑ n ∈ Icc 1 x, weight (fun _ => 1) n *
      (‖bandFn A L n u‖ * ‖bandFn A L n v‖)) ≤ c * kernel (u,v) := by
  have hn : 0 ≤ c * kernel (u,v) := by unfold kernel; positivity
  by_cases hu : |u*L⁻¹| ≤ B
  · by_cases hv : |v*L⁻¹| ≤ B
    · refine le_trans (sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (weight_nn n))
        (h u v hu hv)
      simp only [bandFn,norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (A.unit _))
        (mul_le_of_le_one_right (norm_nonneg _) (A.unit _)) (by positivity) (by positivity)
    · simpa [bandFn,A.support _ (hb.trans_lt (lt_of_not_ge hv))] using hn
  · simpa [bandFn,A.support _ (hb.trans_lt (lt_of_not_ge hu))] using hn
end DeltaOrder
