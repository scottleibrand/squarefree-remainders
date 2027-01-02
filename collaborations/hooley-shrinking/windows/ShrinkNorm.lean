import ShrinkSlow

/-! The norm is in the original counting measure, with the arithmetic
normalization built in. There is no cost for the number of disjoint bands. -/
noncomputable section
open Finset Real CenterWindow DeltaLimit
namespace Shrink

def size (x : ℝ) (f : ℕ → ℝ) := √(∑ n ∈ Icc 1 ⌊x⌋₊, f n ^ 2) / √(x*log x)

theorem size_le (x : ℝ) {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 ⌊x⌋₊, 0 ≤ f n ∧ f n ≤ g n) : size x f ≤ size x g :=
  div_le_div_of_nonneg_right (sqrt_le_sqrt (sum_le_sum fun n hn =>
    pow_le_pow_left₀ (h n hn).1 (h n hn).2 _)) (sqrt_nonneg _)

theorem triangle (x : ℝ) (f g : ℕ → ℝ) :
    size x (fun n => f n + g n) ≤ size x f + size x g := by
  unfold size
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Icc 1 ⌊x⌋₊) f g
  simp_rw [add_sq, sum_add_distrib, mul_assoc (2:ℝ), ← mul_sum,
    sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  linarith only [h]

theorem join (x : ℝ) (S : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    size x (fun n => ∑ i ∈ S, f i n) ≤ ∑ i ∈ S, size x (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [size]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (triangle x (f i) (fun n => ∑ j ∈ S, f j n)).trans (add_le_add le_rfl ih)

theorem scale_size (x : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : ℕ → ℝ) :
    size x (fun n => a*f n) = a*size x f := by
  unfold size
  simp_rw [mul_pow,← mul_sum,sqrt_mul (sq_nonneg a),sqrt_sq ha,mul_div_assoc]

theorem size_ratio (x : ℝ) {w : ℝ} (hw : 0 < w) :
    size x (fun n => delta n w / w) = √(ratio x w) := by
  unfold size ratio mass squareSum
  simp_rw [div_pow,← sum_div]
  rw [div_right_comm _ (x * log x)]
  exact (sqrt_div (by positivity) _).symm

def test (n : ℕ) (a : ℝ) (f : ℝ → ℝ) := ∑ d ∈ n.divisors, f (log d - a)

def pulse (w y : ℝ) := if y ∈ Set.Ioc 0 w then (1:ℝ) else 0

lemma window (n : ℕ) (a w : ℝ) : test n a (pulse w) =
    (↑(n.divisors.filter fun d : ℕ => log d ∈ Set.Ioc a (a+w)).card : ℝ) := by
  unfold test pulse
  rw [← sum_boole]
  refine sum_congr rfl fun i _ => ?_
  simp only [Set.mem_Ioc,sub_pos]
  split_ifs <;> first | rfl | exfalso; grind

/-- The comparison only asks for a one-sided estimate on a signed
contrast. For smooth tests their integrals can be chosen equal. -/
theorem signed {A w : ℝ} (ha : 0 ≤ A) (hw : 0 < w)
    {f g : ℝ → ℝ} (major : ∀ y, pulse w y / w ≤ f y)
    (minor : ∀ y, g y ≤ A*pulse 1 y)
    (n : ℕ) {e : ℝ} (h : ∀ a, test n a (fun y => f y - g y) ≤ e) :
    delta n w / w ≤ A*delta n 1 + e := by
  rw [div_le_iff₀ hw]
  apply ciSup_le
  intro a
  rw [← window,← div_le_iff₀ hw]
  have upper : test n a (pulse w) / w ≤ test n a f := by
    unfold test
    rw [sum_div]
    exact sum_le_sum (fun _ _ => major _)
  have lower : test n a g ≤ A*test n a (pulse 1) := by
    unfold test
    rw [mul_sum]
    exact sum_le_sum (fun _ _ => minor _)
  rw [window] at lower
  have b := lower.trans (mul_le_mul_of_nonneg_left (DeltaOrder.count_le n 1 a) ha)
  have d : test n a f - test n a g ≤ e := by
    simpa only [test,sum_sub_distrib] using h a
  linarith

#print axioms join
#print axioms signed
end Shrink
