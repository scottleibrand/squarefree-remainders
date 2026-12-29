import Current

/-! Elementary substitute for Jensen's inequality in the time estimate.
Rows that are too cheap carry at most half of the mass. -/
namespace Ties
open Finset Real
noncomputable section
variable {d lo hi K L τ : ℝ} {p μ q : Word → ℝ} {r i : Word} {n : ℕ}

theorem threshold (hd : 0 < d) (hlo : 0 < lo) (hhi : 0 < hi) (hK : 0 < K) :
    ∃ τ > 0, τ^d * hi * K = lo/2 := by
  have e : 0 < lo/(2*hi*K) := by positivity
  refine ⟨_,rpow_pos_of_pos e d⁻¹,?_⟩
  rw [rpow_inv_rpow e.le hd.ne']
  field_simp

namespace Current
variable (G : Current p μ d lo hi)
include G

lemma cheap_or_paid (H : Growth p) (hτ : 0 < τ) (hq : 0 < q i) (r : Word) :
    τ * μ i ≤ p r * (q i * (μ i / p i)) +
      (τ * (τ^d * hi) * (p r)^(-d)) * (q i)^(-d) := by
  have pr := H.pos r
  have pi := H.pos i
  have pos := G.positive H i
  have hhi := G.high
  by_cases e : τ*p i ≤ p r*q i
  · have h := mul_le_mul_of_nonneg_right e (div_pos pos pi).le
    rw [mul_assoc,mul_div_cancel₀ _ pi.ne',mul_assoc] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h : (p r*q i)/τ ≤ p i := (div_le_iff₀ hτ).mpr (by linarith)
    have g := rpow_le_rpow_of_nonpos (div_pos (mul_pos pr hq) hτ) h (neg_nonpos.mpr G.dpos.le)
    rw [div_rpow (mul_pos pr hq).le hτ.le,mul_rpow pr.le hq.le,rpow_neg hτ.le,div_inv_eq_mul] at g
    have f := (G.above i).trans (mul_le_mul_of_nonneg_left g hhi.le)
    have t := mul_le_mul_of_nonneg_left f hτ.le
    apply le_add_of_nonneg_of_le (by positivity)
    exact t.trans_eq (by ring)

theorem comparison (H : Growth p) (hL : 0 < L) (hτ : 0 < τ)
    (eq : τ^d * hi * K = lo/2)
    (hr : r.length ≤ n) (hq : ∀ i ∈ cut r (level n), 0 < q i)
    (pack : ∑ i ∈ cut r (level n), (q i)^(-d) ≤ K) :
    τ*lo/(2*L) * watch d L p r ≤ ∑ i ∈ cut r (nodes n), q i * terminal p μ n i := by
  have g := sum_le_sum (s:=cut r (level n)) fun i e => G.cheap_or_paid H hτ (hq i e) r
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,G.level_sum hr] at g
  have pr := H.pos r
  have hhi := G.high
  have a := mul_le_mul_of_nonneg_left pack
    (show 0 ≤ τ*(τ^d*hi)*(p r)^(-d) from by positivity)
  have b := mul_le_mul_of_nonneg_left (G.below r) hτ.le
  have z : τ*(τ^d*hi)*(p r)^(-d)*K = τ*(lo/2)*(p r)^(-d) := by rw [←eq]; ring
  rw [z] at a
  rw [terminal_cut,watch,←mul_div_assoc,←mul_assoc]
  have q' : τ*lo/(2*L)*L = τ*lo/2 := by field_simp
  rw [q',div_le_iff₀ pr]
  linarith

end Current
#print axioms threshold
#print axioms Current.comparison
end
end Ties
