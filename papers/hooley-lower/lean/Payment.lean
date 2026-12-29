import Corners
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def cap : ℝ := 4.195
def gap := cap - moment
def Cash (a d : ℝ) := a - d*gap

lemma cash_mono (h : moment ≤ cap) {a d b e : ℝ} (u : a ≤ b) (v : e ≤ d) :
    Cash a d ≤ Cash b e :=
  sub_le_sub u (mul_le_mul_of_nonneg_right v (sub_nonneg.mpr h))

lemma corner_cash (h : moment ≤ cap) {lo ps hi : List ℝ}
    (lower : List.Forall₂ (· ≤ ·) lo ps)
    (upper : List.Forall₂ (· ≤ ·) ps hi)
    (hr : 0 ≤ residual hi) (x : ℝ) :
    Cash (corner lo hi cap x) (residual hi) ≤ offer (residual ps) ps x := by
  apply le_trans _ (corner_le lower upper moment_nn le_rfl hr x)
  unfold Cash corner gap
  have u := mul_nonneg hr (sub_nonneg.mpr h)
  rcases le_total (residual hi*cap) (score (residual hi) hi x x) with a|a
  · rw [max_eq_right a]
    linarith only [u,le_max_right (residual hi*moment) (score (residual hi) hi x x)]
  rw [max_eq_left a]
  linarith only [le_max_left (residual hi*moment) (score (residual hi) hi x x)]

lemma upper_den {p P v A : ℝ} (pv : 0 ≤ v) (pp : 0 < p) (hp : p ≤ P)
    (a : A ≤ p*v) : A/P ≤ v := by
  rw [div_le_iff₀ (pp.trans_le hp),mul_comm]
  exact a.trans (mul_le_mul_of_nonneg_right hp pv)

lemma charge_pos {s : ℝ} (hs : 0 < s) {F : State → ℝ} (h : positiveScore F) :
    0 ≤ charge s F := by
  unfold charge
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae ?_)
  filter_upwards [state_box hs] with ω hw
  exact h _ _ hw.1

/-- A child certificate pays a bound on the scaled residual charge.
Pull this back through any number of rows, dividing by upper coordinates. -/
lemma scaled_grid {s n k : ℝ} {F : State → ℝ} (hs : 0 < s) (hn : 0 < n)
    (hk : 0 < k) (hf : Safe F) (h : positiveScore F)
    (I : Finset ℕ) (A : ℕ → ℝ) (fits : ∀ i ∈ I, cell n i ⊆ Ioo (1/n) s)
    (bound : ∀ i ∈ I, ∀ p ∈ cell n i, A i ≤ k*4*charge (s-p) (before p F)) :
    ∑ i ∈ I, A i / ((i:ℝ)+1) ≤ k*charge s F := by
  have r := grid_row hn I (fun i => A i / ((i:ℝ)+1) / k) hs hf h fits
  rw [← Finset.sum_div,div_le_iff₀ hk,mul_comm (charge s F)] at r
  apply r
  intro i hi p hp
  have m := fits i hi hp
  have w := upper_den (mul_nonneg hk.le (h.leading_nn
    ⟨lt_trans (by positivity : (0:ℝ)<1/n) m.1,m.2⟩))
    (lt_trans (by positivity : (0:ℝ)<1/n) m.1) hp.2.le
    (A:=A i) (by
      have u := bound i hi p hp
      have hp0 : 0 < p := lt_trans (by positivity : (0:ℝ)<1/n) m.1
      rw [leading]
      field_simp
      linarith only [u])
  rw [div_div_eq_mul_div] at w
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hk,mul_comm (leading s F p)]
  simpa only [mul_comm (A i)] using w

#print axioms corner_cash
#print axioms scaled_grid
end Peaks
