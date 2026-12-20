import AtomBracket

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

def stepSize (D : ℕ) : ℝ := 1/((modulus D).totient:ℝ)/2

lemma step_pos (D : ℕ) : 0 < stepSize D := by
  have := (common_cycle D).1
  unfold stepSize
  positivity

lemma hist_first (D : ℕ) : histogram D (stepSize D) = histogram D 0 := by
  have e : below D (stepSize D) = below D 0 := by
    funext n
    apply propext
    have tp := (common_cycle D).1
    constructor
    · intro le
      by_contra big
      unfold below at le big
      unfold model at le big
      simp only [stepSize,pow_one] at le big
      let m := ((tuples (modulus D).totient 1).filter (safe D n)).card
      have mp : 0 < m := by
        by_contra! sm
        have eq : ((tuples (modulus D).totient 1).filter (safe D n)).card = 0 := Nat.eq_zero_of_le_zero sm
        simp [eq] at big
      have ge : 1/((modulus D).totient:ℝ) ≤ (m:ℝ)/(modulus D).totient :=
        div_le_div_of_nonneg_right (by exact_mod_cast mp) (by positivity)
      have pos : 0 < 1/((modulus D).totient:ℝ) := by positivity
      exact (by linarith : ¬ (1/((modulus D).totient:ℝ) ≤ 1/((modulus D).totient:ℝ)/2)) (ge.trans le)
    exact fun lo => le_trans lo (step_pos D).le
  rw [hist_eq,hist_eq,e]

def lost (D : ℕ) := 1 - (8/π^2)/expected D

lemma lost_limit : Tendsto lost atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=8/π^2)).div expected_limit (by positivity)
  have q := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [div_self (by positivity : (8:ℝ)/π^2 ≠ 0),sub_self] at q
  exact q

lemma first_bound (D : ℕ) :
    law (stepSize D / 2) ≤ histogram D 0 + (1/2 - histogram D 0) * (2 * lost D) := by
  have p := step_pos D
  refine (bracket D (show 0 ≤ stepSize D / 2 by positivity)
    (by linarith : stepSize D / 2 < stepSize D)).trans_eq ?_
  rw [estimate,keep_eq,hist_first,lost,show stepSize D - stepSize D / 2 = stepSize D / 2 by ring]
  field_simp

lemma right_zero (ep : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ law η < law 0 + ε := by
  obtain ⟨D,h⟩ := (lost_limit.eventually (gt_mem_nhds ep)).exists
  have hh : lost D < ε := h
  have hp := step_pos D
  obtain ⟨nn,cap⟩ := hist_range D 0
  refine ⟨_,half_pos hp,lt_of_le_of_lt (first_bound D) ?_⟩
  nlinarith only [hist_below D 0,mul_nonneg nn ep.le,
    mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr hh.le),hh,ep]

end
end LocalLaw
