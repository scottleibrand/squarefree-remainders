import SurviveCut

/-! Compare the total cost beyond the two cutoffs to the surviving fraction. -/
namespace ShiftGap.Envelope
open Finset Real Orders Rankin Filter
open scoped Classical
noncomputable section

def separates (t : Finset ℕ) (γ : ℝ) : Prop :=
  ∀ n, ¬Covers t n → ∀ s : Finset ℕ, Good s →
    γ + ∑ q ∈ s \ t, density q ≤ fraction t n

variable {u j r : ℕ}

lemma cost_eq (u : ℕ) : cost u = (2*(u:ℝ)+7)/2^u := by
  rw [cost,specialCost,← add_div];ring

lemma low_eq (u : ℕ) :
    low (2*u+2) = 1/(128*(2*(u:ℝ))*(2*u+1)) := by
  unfold low
  push_cast
  ring

lemma sufficient_budget (up : 1 ≤ u) (lo : j + (special u).card ≤ u)
    (large : 6912*(u:ℝ)^3 < 2^j) : cost u < reward u := by
  have h : (1:ℝ) ≤ u := by exact_mod_cast up
  have pu : 0 < (u:ℝ) := by linarith
  have a : (2*(u:ℝ)+7)*(128*(2*u)*(2*u+1)) < 2^j := by
    calc
      _ ≤ (9*(u:ℝ))*(128*(2*u)*(3*u)) := by gcongr <;> linarith
      _ = 6912*(u:ℝ)^3 := by ring
      _ < _ := large
  rw [cost_eq,reward,low_eq,div_div]
  have size : (2:ℝ)^j * 2^(special u).card ≤ 2^u := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) lo
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul,← mul_assoc]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right a (by positivity)) size

lemma large_power (rp : 1 ≤ r) :
    ∀ᶠ j : ℕ in atTop, 6912*((r*j:ℕ):ℝ)^3 < 2^j := by
  have pr : 0 < (r:ℝ) := by exact_mod_cast rp
  have bound := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3
    (by norm_num : (1:ℝ) < 2)).bound (by positivity : (0:ℝ) < 1/(13824*(r:ℝ)^3))
  filter_upwards [bound] with j hj
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℝ)^3),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^j)] at hj
  rw [Nat.cast_mul,mul_pow]
  field_simp at hj
  linarith [show (0:ℝ) < 2^j by positivity]

lemma unscaled (rp : 1 ≤ r) (h : (special u).card*r ≤ (r-1)*u) :
    (special u).card ≤ u := by
  apply Nat.le_of_mul_le_mul_right _ rp
  exact h.trans ((Nat.mul_le_mul_right u (Nat.sub_le r 1)).trans_eq (Nat.mul_comm ..))

lemma scaled (rp : 1 ≤ r) (h : (special (r*j)).card*r ≤ (r-1)*(r*j)) :
    j+(special (r*j)).card ≤ r*j := by
  have price : (special (r*j)).card ≤ (r-1)*j := by
    apply Nat.le_of_mul_le_mul_right _ rp
    rw [Nat.mul_assoc (r-1),Nat.mul_comm j r]
    exact h
  calc
    _ ≤ j+(r-1)*j := Nat.add_le_add_left price j
    _ = r*j := by rw [Nat.add_comm,← Nat.succ_mul,show (r-1).succ = r by omega]

theorem separate (hyp : sparse) : ∃ t : Finset ℕ, Good t ∧
    ∃ γ : ℝ, 0 < γ ∧ separates t γ := by
  obtain ⟨r,rp,lim⟩ := hyp
  obtain ⟨B,size⟩ := eventually_atTop.mp lim
  obtain ⟨j,pow,above⟩ := ((large_power rp).and (eventually_ge_atTop (B+6))).exists
  let u := r*j
  have big : j ≤ u := Nat.le_mul_of_pos_left _ rp
  have up : 6 ≤ u := by omega
  have lb : B ≤ u := by omega
  have small := sufficient_budget (by omega : 1 ≤ u) (scaled rp (size u lb)) pow
  refine ⟨cutoff u,cut_good u,reward u - cost u,sub_pos.mpr small,?_⟩
  intro n nc s hs
  have a := cut_reward (by omega : 1 ≤ u) nc
  have b := cut_cost (fun i hi => unscaled rp (size i hi)) up lb hs
  linarith

end
end ShiftGap.Envelope
