import Divisors
import TauLimit

/- The exact arithmetic inputs in the notation of Applied's DeltaLimit. -/
open Finset Filter Topology
noncomputable section
namespace DeltaLimit

lemma total_one (x : ℕ) :
    total (fun _ => 1) x = ∑ n ∈ Icc 1 x, (n.divisors.card : ℝ)^2 := by
  simp [total,weight,tau]

theorem total_limit :
    Tendsto (fun x : ℕ => total (fun _ => 1) x / ((x:ℝ)*(Real.log x)^3))
    atTop (𝓝 (1/Real.pi^2)) := by
  simpa only [total_one] using DivisorMean.tau_square_limit

theorem total_along {x : ℕ → ℕ} (grows : Tendsto x atTop atTop) :
    Tendsto (fun i => total (fun _ => 1) (x i) / ((x i:ℝ)*(Real.log (x i))^3))
    atTop (𝓝 (1/Real.pi^2)) :=
  total_limit.comp grows

theorem total_bounds : ∀ᶠ x : ℕ in atTop,
    1/(2*Real.pi^2) * ((x:ℝ)*(Real.log x)^3) ≤ total (fun _ => 1) x ∧
    total (fun _ => 1) x ≤ 2/Real.pi^2 * ((x:ℝ)*(Real.log x)^3) := by
  simpa only [total_one] using DivisorMean.tau_square_bounds

lemma total_ge_one {x : ℕ} (hx : 1 ≤ x) : 1 ≤ total (fun _ => 1) x := by
  rw [total_one]
  have h := single_le_sum (f:=fun n : ℕ => (n.divisors.card : ℝ)^2)
    (fun _ _ => sq_nonneg _) (mem_Icc.mpr ⟨le_refl 1,hx⟩)
  simpa only [Nat.divisors_one,card_singleton,Nat.cast_one,one_pow] using h

/-- A uniform positive lower constant for all x with positive log.
    No adjustment to an existing sequence of cutoffs is needed. -/
theorem total_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 0 < Real.log x →
      c * ((x:ℝ)*(Real.log x)^3) ≤ total (fun _ => 1) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 total_bounds
  let S := ∑ n ∈ range N, |(n:ℝ)*(Real.log n)^3|
  have hs : 0 ≤ S := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨min (1/(2*Real.pi^2)) (1/(1+S)),by positivity,fun x hx => ?_⟩
  have x1 : 1 ≤ x := Nat.one_le_iff_ne_zero.mpr (fun e => by simp [e] at hx)
  have x0 : 0 ≤ (x:ℝ)*(Real.log x)^3 := by positivity
  by_cases hn : N ≤ x
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) x0).trans (hN x hn).1
  apply le_trans _ (total_ge_one x1)
  apply (mul_le_mul_of_nonneg_right (min_le_right _ _) x0).trans
  rw [one_div, inv_mul_le_iff₀ (by positivity : 0 < 1+S),mul_one]
  have h : |(x:ℝ)*(Real.log x)^3| ≤ S :=
    single_le_sum (f:=fun n : ℕ => |(n:ℝ)*(Real.log n)^3|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge hn))
  exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left zero_le_one))

#print axioms total_limit
#print axioms total_along
#print axioms total_bounds
#print axioms total_ge_one
#print axioms total_lower

end DeltaLimit
