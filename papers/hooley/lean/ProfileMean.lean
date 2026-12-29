import TauTotal
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Finite averages for the normalized squared-divisor law. -/
noncomputable section
open Filter Topology Finset DeltaLimit
namespace DivisorProfile

def average (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * f n) / total (fun _ => 1) x

lemma weight_nn (n : ℕ) : 0 ≤ weight (fun _ => 1) n := mul_nonneg zero_le_one (sq_nonneg (tau n))

lemma average_add (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n => f n + g n) = average x f + average x g := by
  simp only [average,mul_add,sum_add_distrib,add_div]

lemma average_sub (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n => f n - g n) = average x f - average x g := by
  simp only [average,mul_sub,sum_sub_distrib,sub_div]

lemma average_mul (x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    average x (fun n => c * f n) = c * average x f := by
  simp only [average,mul_left_comm (weight _ _),← mul_sum, mul_div_assoc]

lemma average_const {x : ℕ} (h : 1 ≤ x) (c : ℝ) :
    average x (fun _ => c) = c := by
  have ht : 0 < total (fun _ => 1) x := zero_lt_one.trans_le (total_ge_one h)
  rw [average, ← sum_mul]
  change total (fun _ => 1) x * c / total (fun _ => 1) x = c
  field_simp

lemma average_mono {x : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Icc 1 x, f n ≤ g n) :
    average x f ≤ average x g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n hn =>
    mul_le_mul_of_nonneg_left (h n hn) (weight_nn n))
      (sum_nonneg fun n _ => weight_nn n)

lemma average_congr {x : ℕ} {f g : ℕ → ℝ} (h : ∀ n ∈ Icc 1 x, f n = g n) :
    average x f = average x g :=
  le_antisymm (average_mono fun n hn => (h n hn).le) (average_mono fun n hn => (h n hn).ge)

lemma average_nn {x : ℕ} {f : ℕ → ℝ} (h : ∀ n ∈ Icc 1 x, 0 ≤ f n) :
    0 ≤ average x f :=
  div_nonneg (sum_nonneg fun n hn => mul_nonneg (weight_nn n) (h n hn))
    (sum_nonneg fun n _ => weight_nn n)

lemma average_abs {x : ℕ} {f g r : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 x, |f n - g n| ≤ r n) :
    |average x f - average x g| ≤ average x r := by
  apply abs_le.mpr
  constructor
  · rw [neg_le,neg_sub,← average_sub]
    exact average_mono fun n hn => by linarith [(abs_le.mp (h n hn)).1]
  rw [← average_sub]
  exact average_mono fun n hn => (abs_le.mp (h n hn)).2

lemma average_dist {x : ℕ} (hx : 1 ≤ x) {f g : ℕ → ℝ} {r : ℝ}
    (h : ∀ n ∈ Icc 1 x, |f n - g n| ≤ r) :
    |average x f - average x g| ≤ r :=
  (average_abs (r:=fun _ => r) h).trans_eq (average_const hx r)

/-- Approximation by sequences that already have limits. No uniformity
in the convergence rate of the approximating sequences is required. -/
theorem by_approx {f : ℕ → ℝ}
    (h : ∀ r : ℝ, 0 < r → ∃ g : ℕ → ℝ, (∃ c, Tendsto g atTop (𝓝 c)) ∧
      ∀ᶠ x in atTop, |f x - g x| ≤ r) :
    ∃ c, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨g,⟨c,hc⟩,hg⟩ := h (ε/5) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hg.and (Metric.tendsto_nhds.mp hc (ε/5) (by positivity)))
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN m hm
  obtain ⟨h₃,h₄⟩ := hN n hn
  rw [Real.dist_eq] at h₂ h₄ ⊢
  have A := abs_le.mp h₁
  have B := abs_lt.mp h₂
  have C := abs_le.mp h₃
  have D := abs_lt.mp h₄
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

#print axioms by_approx
end DivisorProfile
