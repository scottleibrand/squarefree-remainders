import PlusTotal
import RepresentationConstant

/-! Except for translates of the single-row exceptional set, adding a
sufficiently large fixed number of random powers to an odd input gives
the odd squarefree density. The input can be much shorter than H bits. -/
namespace PlusRow
open Representation Real Filter
noncomputable section
variable {η : ℝ}

theorem limit (ep : 0 < η) :
    ∃ B : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∀ m ≥ M,
    ∀ᶠ H : ℕ in atTop, ∀ y, Odd y → y ≤ 2^(H+1) → ¬unusual B δ H m y →
      |total H (m+1) (win y) - (8/π^2)*(H:ℝ)^(m+1)| ≤ η*(H:ℝ)^(m+1) := by
  let δ := η/15
  have dp : 0 < δ := by unfold δ;positivity
  obtain ⟨r,_,tail⟩ := tails
  obtain ⟨D,t⟩ := tail δ dp
  obtain ⟨B,bd,e⟩ := ((eventually_ge_atTop D).and (Metric.tendsto_nhds.mp expected_limit δ dp)).exists
  rw [Real.dist_eq] at e
  obtain ⟨J,mix⟩ := finite_mix B dp
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ)
  have rp : 0 < (R:ℝ) := (by positivity : 0 < 1/δ).trans hR
  have sm : 1/(R:ℝ) ≤ δ := by
    rw [div_le_iff₀ rp,mul_comm]
    exact (div_lt_iff₀ dp).mp hR |>.le
  refine ⟨B,δ,dp,max r J,?_⟩
  intro m hm
  filter_upwards [periods (common_cycle B) dp m,eventually_ge_atTop (2^(2*R)),
    eventually_ge_atTop (m+2)] with H per big cap
  intro y odd le g
  let x := pad B (height H m)-y
  obtain ⟨a,b⟩ := losses (t B bd) ((le_max_left ..).trans hm)
    (by exact_mod_cast rp : 0 < R) sm dp big cap odd le g
  have c := abs_le.mp (per x)
  have d := abs_le.mp (mix (m+1) (by omega) x)
  have f := abs_le.mp e.le
  have p : 0 ≤ (H:ℝ)^(m+1) := by positivity
  rw [show η = 15*δ by unfold δ;ring,abs_le]
  unfold x at c d
  constructor <;> linarith only [a,b,c,mul_le_mul_of_nonneg_right d.1 p,
    mul_le_mul_of_nonneg_right d.2 p,mul_le_mul_of_nonneg_right f.1 p,
    mul_le_mul_of_nonneg_right f.2 p,mul_nonneg dp.le p]

#print axioms limit
end
end PlusRow
