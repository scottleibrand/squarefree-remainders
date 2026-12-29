import PriceBins
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! At depth n a single vertex carries an exponentially small fraction
of the flow. The number of available price bins grows only linearly. -/
namespace Ties
open Real Filter Finset
noncomputable section
variable {p μ : Word → ℝ} {w i : Word} {n m B D : ℕ}
  {d lo hi ε : ℝ} {A : Finset Word}

theorem power_decay (H : Growth p) (hd : 0 < d)
    (e : w <+: i) (h : i.length = w.length + n) :
    ((5/2:ℝ)^d)^n * (p i)^(-d) ≤ (p w)^(-d) := by
  obtain ⟨u,rfl⟩ := e
  have g := (H.stretch w u).1
  rw [List.length_append] at h
  rw [Nat.add_left_cancel h] at g
  have y := rpow_le_rpow_of_nonpos (H.pos _) g (neg_nonpos.mpr hd.le)
  rw [mul_rpow (by positivity) (H.pos _).le,
      show (2/5:ℝ)=(5/2:ℝ)⁻¹ by norm_num,inv_pow,inv_rpow (by positivity),
      rpow_neg (by positivity),inv_inv,←rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 5/2),
      mul_comm (n:ℝ),rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 5/2)] at y
  exact y

def binCost (m : ℕ) (d lo hi : ℝ) (n : ℕ) :=
  ((n+1:ℝ)*m)*(hi/lo)/((5/2:ℝ)^d)^n

theorem choose_distance (hd : 0 < d) (a : 0 < lo) (b : 0 < hi)
    (u : 0 < m) (v : 0 < ε) : ∃ n, binCost m d lo hi n < ε := by
  let t := (5/2:ℝ)^d
  have hp : 1 < t := one_lt_rpow (by norm_num) hd
  let c := (m:ℝ)*(hi/lo)
  have hc : 0 < c := by unfold c; positivity
  have k := isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 1 hp
  obtain ⟨n,y,g⟩ := ((k.def (show 0 < ε/(3*c) by positivity)).and
    (eventually_ge_atTop 2)).exists
  have h : (2:ℝ) ≤ n := by exact_mod_cast g
  have tp : 0 < t := zero_lt_one.trans hp
  simp only [pow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ t^n)] at y
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at y
  refine ⟨n,?_⟩
  unfold binCost
  rw [div_lt_iff₀ (by positivity)]
  change _ < ε*t^n
  rw [mul_assoc ((n:ℝ)+1)]
  change (n+1:ℝ)*c < _
  nlinarith

theorem bin_bound (H : Growth p) (hd : 0 < d) (a : 0 < lo) (b : 0 < hi)
    (low : lo*(p w)^(-d) ≤ μ w) (high : ∀ i, μ i ≤ hi*(p i)^(-d))
    (no : ¬Crowded p n B D m w)
    (sub : ∀ i ∈ A, w <+: i ∧ i.length = w.length+n ∧ Marked p B D i) :
    ∑ i ∈ A, μ i ≤ binCost m d lo hi n * μ w := by
  let t := ((5/2:ℝ)^d)^n
  have ht : 0 < t := by unfold t; positivity
  have mw := (mul_pos a (rpow_pos_of_pos (H.pos w) _)).trans_le low
  have one (i) (k : i ∈ A) : μ i ≤ ((hi/lo)*μ w)/t := by
    apply (le_div_iff₀' ht).mpr
    apply le_trans (mul_le_mul_of_nonneg_left (high i) ht.le)
    rw [mul_left_comm t]
    apply (mul_le_mul_of_nonneg_left (power_decay H hd (sub i k).1 (sub i k).2.1) b.le).trans
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' a).mpr low) b.le
  apply (sum_le_sum one).trans
  rw [sum_const,nsmul_eq_mul]
  have k : (#A:ℝ) ≤ ((n:ℝ)+1)*m := by exact_mod_cast sparse_count H no sub
  apply (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ ((hi/lo)*μ w)/t)).trans_eq
  unfold binCost t
  ring

#print axioms choose_distance
#print axioms bin_bound
end
end Ties
