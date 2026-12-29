import CenterTotient

/-! The reciprocal lcm sum in one fixed divisor window, bounded below by
the totient contribution of every common divisor up to its lower endpoint. -/
open Finset
noncomputable section
namespace CenterWindow
open DivisorMean

def band (y z : ℝ) := Ioc ⌊y⌋₊ ⌊z⌋₊

lemma band_pos {y z : ℝ} {d : ℕ} (h : d ∈ band y z) : 0 < d :=
  (Nat.zero_le _).trans_lt (mem_Ioc.mp h).1

def reciprocal (a d : ℕ) : ℝ := if a ∣ d then 1/(d:ℝ) else 0

def row (y z : ℝ) (a : ℕ) : ℝ := ∑ d ∈ band y z, reciprocal a d

lemma row_eq {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) {a : ℕ} (ha : 0 < a) :
    row y z a = (1:ℝ)/a * (harmonicSum (z/a) - harmonicSum (y/a)) := by
  have h : Icc 1 ⌊y⌋₊ ⊆ Icc 1 ⌊z⌋₊ := Icc_subset_Icc le_rfl (Nat.floor_mono hyz)
  have e : band y z = Icc 1 ⌊z⌋₊ \ Icc 1 ⌊y⌋₊ := by
    ext i
    simp only [band,mem_Ioc,mem_sdiff,mem_Icc]
    omega
  rw [row,e,sum_sdiff_eq_sub h,mul_sub,← harmonic_multiples ha (hy.trans hyz),
    ← harmonic_multiples ha hy]
  simp only [reciprocal,sum_filter]

theorem row_lower {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) {a : ℕ} (ha : a ∈ Icc 1 ⌊y⌋₊) :
    (1:ℝ)/a * (Real.log z - Real.log y - 2) ≤ row y z a := by
  have ha1 : 0 < a := (mem_Icc.mp ha).1
  have h0 := zero_lt_one.trans_le hy
  have hy' := (div_mem hy ha).2.1
  have hz' := hy'.trans (div_le_div_of_nonneg_right hyz (by positivity))
  have l := (abs_le.mp (harmonic hz')).1
  have r := (abs_le.mp (harmonic hy')).2
  have ha0 : (0:ℝ) < a := by positivity
  rw [Real.log_div (h0.trans_le hyz).ne' ha0.ne'] at l
  rw [Real.log_div h0.ne' ha0.ne'] at r
  rw [row_eq h0.le hyz ha1]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold harmonicSum
  linarith

lemma reciprocal_pair (y : ℝ) {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    (∑ a ∈ Icc 1 ⌊y⌋₊, (a.totient:ℝ) * reciprocal a d * reciprocal a e)
      ≤ 1/(d.lcm e:ℝ) := by
  let s := (Icc 1 ⌊y⌋₊).filter (fun a => a ∣ d ∧ a ∣ e)
  have h : s ⊆ (d.gcd e).divisors := fun _ ha =>
    Nat.mem_divisors.mpr ⟨Nat.dvd_gcd_iff.mpr (mem_filter.mp ha).2,
      (Nat.gcd_pos_of_pos_left e hd).ne'⟩
  have ts : (∑ a ∈ s, (a.totient:ℝ)) ≤ (d.gcd e:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg h (f:=fun a => (a.totient:ℝ))
      (fun _ _ _ => by positivity)).trans_eq
    rw [← Nat.cast_sum,Nat.sum_totient]
  calc
    _ = (∑ a ∈ s, (a.totient:ℝ)) / ((d:ℝ)*e) := by
      rw [Finset.sum_div,show s = _ from rfl,sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h1 : a ∣ d <;> by_cases h2 : a ∣ e <;>
        simp [reciprocal,h1,h2]
      ring
    _ ≤ (d.gcd e:ℝ) / ((d:ℝ)*e) := div_le_div_of_nonneg_right ts (by positivity)
    _ = _ := by
      have hg := Nat.gcd_pos_of_pos_left e hd
      have hl := Nat.lcm_pos hd he
      have eq : (d.gcd e:ℝ) * d.lcm e = (d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
      rw [← eq]
      field_simp

def lcmSum (y z : ℝ) : ℝ := ∑ d ∈ band y z, ∑ e ∈ band y z, 1/(d.lcm e:ℝ)

theorem sum_pair (y z : ℝ) :
    (∑ a ∈ Icc 1 ⌊y⌋₊, (a.totient:ℝ) * row y z a ^ 2) ≤ lcmSum y z := by
  have e (a : ℕ) : (a.totient:ℝ) * row y z a ^ 2 =
      ∑ d ∈ band y z, ∑ e ∈ band y z, (a.totient:ℝ) * reciprocal a d * reciprocal a e := by
    rw [sq,← mul_assoc,row, Finset.mul_sum _ _ (a.totient:ℝ),Finset.sum_mul]
    exact sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp_rw [e]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [sum_comm]
  exact sum_le_sum fun _ he => reciprocal_pair _ (band_pos hd) (band_pos he)

theorem lcm_lower {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) (hw : 2 ≤ Real.log z - Real.log y) :
    (6/Real.pi^2) * (Real.log y - 1) * (Real.log z - Real.log y - 2)^2 ≤ lcmSum y z := by
  apply (mul_le_mul_of_nonneg_right (totient_lower hy) (sq_nonneg _)).trans
  apply le_trans _ (sum_pair _ _)
  rw [totientSum,Finset.sum_mul]
  refine sum_le_sum fun a ha => ?_
  have h := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hw))
    (row_lower hy hyz ha) 2
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  rw [mul_pow,div_pow,one_pow]
  exact le_of_eq (by ring)

#print axioms reciprocal_pair
#print axioms lcm_lower

end CenterWindow
