import Four
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ZetaValues

/-! A log-scale lower bound for the totient weight. Only a one-sided
Basel estimate is needed. -/
open Finset
noncomputable section
namespace CenterWindow
open DivisorMean

def harmonicSum (x : ℝ) : ℝ := ∑ n ∈ Icc 1 ⌊x⌋₊, 1 / (n:ℝ)
def totientSum (x : ℝ) : ℝ := ∑ a ∈ Icc 1 ⌊x⌋₊, (a.totient:ℝ) / (a:ℝ)^2

theorem totient_convolution {x : ℝ} (hx : 0 ≤ x) : harmonicSum x =
    ∑ a ∈ Icc 1 ⌊x⌋₊, (a.totient:ℝ)/(a:ℝ)^2 *
      ∑ b ∈ Icc 1 ⌊x/a⌋₊, 1/(b:ℝ)^2 := by
  simp only [Finset.mul_sum]
  rw [← factors (f:=fun a b => (a.totient:ℝ)/(a:ℝ)^2 * (1/(b:ℝ)^2)) x hx]
  apply sum_congr rfl
  intro n hn
  have hn0 : 0 < n := (mem_Icc.mp hn).1
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (a.totient:ℝ)/(a:ℝ)^2 * (1/(b:ℝ)^2))]
  calc
    (1:ℝ)/n = (∑ a ∈ n.divisors, (a.totient:ℝ)) / (n:ℝ)^2 := by
      rw [← Nat.cast_sum,Nat.sum_totient]
      field_simp
    _ = _ := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro a ha
      have e : (a:ℝ) * ↑(n/a) = n := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
      rw [div_mul_div_comm, mul_one, ← mul_pow, e]

theorem totient_lower {x : ℝ} (hx : 1 ≤ x) :
    (6/Real.pi^2)*(Real.log x-1) ≤ totientSum x := by
  have h : Real.log x - 1 ≤ harmonicSum x := by
    unfold harmonicSum
    linarith only [(abs_le.mp (harmonic hx)).1]
  have e : harmonicSum x ≤ totientSum x * (Real.pi^2/6) := by
    rw [totient_convolution (zero_le_one.trans hx),totientSum,Finset.sum_mul]
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have he := mul_le_mul_of_nonneg_left (h.trans e) (by positivity : 0 ≤ 6/Real.pi^2)
  apply he.trans
  exact le_of_eq (by field_simp)

lemma div_floor {d n : ℕ} {x : ℝ} (hx : 0 ≤ x) (hd : 0 < d) :
    n ≤ ⌊x/d⌋₊ ↔ d*n ≤ ⌊x⌋₊ := by
  rw [Nat.le_floor_iff (by positivity),Nat.le_floor_iff hx,le_div_iff₀' (by positivity),
    Nat.cast_mul]

lemma multiples {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, f n = ∑ m ∈ Icc 1 ⌊x/d⌋₊, f (d*m) := by
  symm
  refine sum_bij (fun m _ => d*m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨h0,h1⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd h0,(div_floor hx hd).mp h1⟩,dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hd.ne' he
  · intro n hn
    obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h0,h1⟩ := mem_Icc.mp hn
    exact ⟨m,mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul (Nat.ne_of_gt h0)),
      (div_floor hx hd).mpr h1⟩,rfl⟩

lemma harmonic_multiples {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊ with d ∣ n, (1:ℝ)/n = (1:ℝ)/d * harmonicSum (x/d) := by
  rw [multiples hd hx, harmonicSum,Finset.mul_sum]
  apply sum_congr rfl
  intro n _
  rw [Nat.cast_mul,div_mul_div_comm,one_mul]

#print axioms totient_lower
#print axioms harmonic_multiples

end CenterWindow
