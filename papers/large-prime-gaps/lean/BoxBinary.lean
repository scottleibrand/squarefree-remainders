import BoxPair
import Mathlib.Analysis.Real.Sqrt

/-! The binary cost depends only on the number of frozen digits. -/
namespace Protected
open Real Finset
noncomputable section

def tent (s : ℝ) (t i : ℕ) := exp (-(s*log 2) * |(i:ℝ) - t|)
def middle (b s : ℝ) (A : Axis) (i : ℕ) :=
  factor s 2 i * √(mass 2 A i) * offset b s 2 A

lemma middle_pos (b s : ℝ) (A : Axis) (i : ℕ) : 0 ≤ middle b s A i :=
  mul_nonneg (mul_nonneg (factor_pos ..).le (sqrt_nonneg _)) (offset_pos ..).le

lemma cost_two (b s : ℝ) (A : Axis) (i : ℕ) :
    factor s 2 i * offset b s 2 A = exp (s*log 2*((i:ℝ)-A.cost)) := by
  simp only [factor,offset,price,↓reduceIte,Nat.cast_ofNat,←exp_nat_mul,←exp_add]
  congr 1
  ring

lemma binary_high {A : Axis} (ha : Legal A 2)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (i : ℕ) :
    factor s 2 i ^ 4 * mass 2 A i * offset b s 2 A ^ 4 ≤ 1 := by
  have r : rate (price b 2) (4*s) 2 ≤ 1 := by
    simp only [rate,price,↓reduceIte,Nat.cast_ofNat,max_le_iff,exp_le_one_iff]
    constructor
    · nlinarith [log_pos (by norm_num : (1:ℝ) < 2)]
    · linarith
  have h := (prefix_cap (by norm_num) ha hb (show 0 < 4*s by positivity) i).trans
    (pow_le_one₀ (rate_pos ..).le r)
  rw [show 4*s=2*(2*s) by ring,factor_two,factor_two,offset_two,offset_two,←pow_mul,←pow_mul] at h
  exact h

theorem middle_le {A : Axis} (ha : Legal A 2)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (i : ℕ) :
    middle b s A i ≤ tent s A.cost i := by
  have fg := factor_pos s 2 i
  have off := offset_pos b s 2 A
  have mg := mass_pos 2 A i
  unfold tent
  rcases le_total (i:ℝ) A.cost with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l),neg_mul_neg,←cost_two b]
    unfold middle
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right fg.le
      (sqrt_le_one.mpr (mass_le ..))) off.le
  rw [abs_of_nonneg (sub_nonneg.mpr l),neg_mul,exp_neg,←cost_two b]
  rw [←one_div, le_div_iff₀ (mul_pos fg off)]
  have h : (middle b s A i * (factor s 2 i * offset b s 2 A))^2 ≤ 1 := by
    unfold middle
    simp only [mul_pow,sq_sqrt mg]
    convert binary_high ha hb hs hs' i using 1
    ring
  nlinarith

lemma binary_single {A : Axis} (ha : Legal A 2)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (i : ℕ) :
    single b s 2 A i ≤ tent s A.cost i := by
  have mg := mass_pos 2 A i
  have le : mass 2 A i ≤ √(mass 2 A i) :=
    (le_sqrt mg mg).mpr (by nlinarith [mass_le 2 A i])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (factor_pos s 2 i).le) (offset_pos b s 2 A).le).trans (middle_le ha hb hs hs' i)

theorem binary_pair {A : Axis} (ha : Legal A 2)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (hs' : 4*s ≤ 1) (i j : ℕ) :
    pair b s 2 A i j ≤ 2 * (tent s A.cost i * tent s A.cost j) := by
  have g : prior 2 A i j ≤ 2 * (√(mass 2 A i) * √(mass 2 A j)) := by
    unfold prior
    split
    next h =>
      rw [show i = 0 by omega,show j = 0 by omega,mass_zero,sqrt_one]
      norm_num
    rw [←sqrt_mul (mass_pos ..)]
    have m := mass_pos 2 A (max i j)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (le_sqrt m (mul_nonneg (mass_pos ..) (mass_pos ..))).mpr
    rw [sq]
    exact mul_le_mul (mass_anti _ _ (le_max_left _ _)) (mass_anti _ _ (le_max_right _ _)) m (mass_pos ..)
  refine le_trans (b := 2 * (middle b s A i * middle b s A j)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul (middle_le ha hb hs hs' i) (middle_le ha hb hs hs' j)
      (middle_pos ..) (exp_pos _).le) (by norm_num))
  unfold pair middle
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g
    (mul_nonneg (factor_pos ..).le (factor_pos ..).le)) (sq_nonneg _)) ?_
  exact le_of_eq (by ring)

#print axioms binary_pair
end
end Protected
