import DeltaPole
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! Estimate the smoothed cosine sum by taking the log norm of a finite
Euler product. The cutoff has to be sufficiently large for the three
points used in the final comparison, with no uniformity in this cutoff. -/
noncomputable section
open Real Filter Topology Finset
namespace DeltaOrder

def coeff (p : ℕ) (a : ℝ) := (p:ℝ)⁻¹ * exp (-a * log p)
def smoothed (n : ℕ) (a b : ℝ) :=
  ∑ p ∈ n.primesBelow, coeff p a * cos (b * log p)

/-- A summable bound on the Taylor remainders independent of the cutoff. -/
theorem inv_sq (n : ℕ) :
    ∑ p ∈ n.primesBelow, ((p:ℝ)⁻¹)^2 ≤ 2 := by
  suffices (∑ j ∈ Icc 1 n, ((j:ℝ)⁻¹)^2) ≤ 2 - (n:ℝ)⁻¹ by
    refine le_trans ?_ (this.trans (sub_le_self _ (by positivity)))
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro j hj
    obtain ⟨hl,hp⟩ := Nat.mem_primesBelow.mp hj
    exact mem_Icc.mpr ⟨hp.pos,hl.le⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]; norm_num
    have aux : ((↑(n+1:ℕ):ℝ)⁻¹)^2 ≤ (n:ℝ)⁻¹ - (↑(n+1:ℕ):ℝ)⁻¹ := by
      push_cast
      field_simp
      linarith
    linarith

private theorem cpow_eval {p : ℕ} (hp : Nat.Prime p) (a b : ℝ) :
    ‖(p:ℂ)^(-argZ a b)‖ = coeff p a ∧
    ((p:ℂ)^(-argZ a b)).re = coeff p a * cos (b * log p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne_zero),
    ← Complex.ofReal_log hp'.le, Complex.norm_exp, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, argZ_re, argZ_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [show log p * -(1+a) = -log p + -a * log p by ring,
    exp_add, exp_neg, exp_log hp', show log p * -b = -(b*log p) by ring, cos_neg]
  exact ⟨rfl,rfl⟩

private theorem euler_step {p : ℕ} (hp : Nat.Prime p) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    let z := (p:ℂ)^(-argZ a b)
    ‖(1-z)⁻¹‖ ≠ 0 ∧ |log ‖(1-z)⁻¹‖ - coeff p a * cos (b*log p)| ≤ ((p:ℝ)⁻¹)^2 := by
  let z := (p:ℂ)^(-argZ a b)
  obtain ⟨hn,hr⟩ := cpow_eval hp a b
  have l : ‖z‖ ≤ (p:ℝ)⁻¹ := by
    unfold z
    rw [hn,coeff]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (log_nonneg (by exact_mod_cast hp.pos))))
  have h : ‖z‖ ≤ 1 / 2 := l.trans (by
    rw [one_div]
    exact one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ p by exact_mod_cast hp.two_le)
      |> fun q => by simpa only [one_div] using q)
  have hlt : ‖z‖ < 1 := by linarith
  have hnz : 1-z ≠ 0 := sub_ne_zero.mpr fun e => by
    rw [← e,norm_one] at hlt
    exact (lt_irrefl _) hlt
  refine ⟨norm_ne_zero_iff.mpr (inv_ne_zero hnz),?_⟩
  rw [← hr, ← Complex.log_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((Complex.norm_log_one_sub_inv_sub_self_le hlt).trans ?_)
  have hrec : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-‖z‖)]
    linarith
  have hs := pow_le_pow_left₀ (norm_nonneg z) l 2
  linarith [mul_le_mul_of_nonneg_left hrec (sq_nonneg ‖z‖)]

lemma log_euler {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop,
       |log ‖riemannZeta (argZ a b)‖ - smoothed n a b| ≤ 3 := by
  have hs : 1 < (argZ a b).re := by simp [ha]
  have lim := (riemannZeta_eulerProduct hs).norm.log
    (norm_ne_zero_iff.mpr (riemannZeta_ne_zero_of_one_le_re hs.le))
  filter_upwards [(Metric.tendsto_nhds.mp lim) 1 zero_lt_one] with n hn
  rw [dist_comm, Real.dist_eq] at hn
  let f := fun p : ℕ => (1 - (p : ℂ) ^ (-argZ a b))⁻¹
  have h (p) (hp : p ∈ n.primesBelow) := euler_step (Nat.mem_primesBelow.mp hp).2 ha b
  apply le_trans (abs_sub_le _ (log ‖∏ p ∈ n.primesBelow, f p‖) _)
  refine (add_le_add hn.le ?_).trans (by norm_num : (1:ℝ)+2 ≤ 3)
  rw [norm_prod,log_prod (fun p hp => (h p hp).1),smoothed, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp => (h p hp).2).trans (inv_sq n))

theorem smooth_uniform (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 < a → a + |b| ≤ R →
      ∀ᶠ n : ℕ in atTop, |smoothed n a b + log (a + |b|)| ≤ C := by
  obtain ⟨C,hC,h⟩ := zeta_uniform R
  refine ⟨3 + C,by positivity,?_⟩
  intro a b ha hab
  filter_upwards [log_euler ha b] with n hn
  obtain ⟨h₁,h₂⟩ := abs_le.mp hn
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h a b ha hab)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms smooth_uniform
end DeltaOrder
