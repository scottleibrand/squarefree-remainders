import TwinDecay

/-! Uniform finite error for any superset of the relevant primes. -/
namespace PairBound.Correlation
open Finset
open scoped Classical
noncomputable section

variable {P A B : Finset ℕ} {p n q r X h T : ℕ}
open Twins

variable {R k j : ℕ}


lemma tail_main (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    ∑ z ∈ tail P (R^(21*k)), (X:ℝ)*prob h z.1 z.2 ≤ (R:ℝ)^(24*k+1)*total^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (double_bound a (R^(21*k))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  obtain ⟨u,l⟩ := mem_filter.mp hz
  obtain ⟨b,c⟩ := member u
  apply scale_bound s.pos (lt_of_not_ge l) (mul_nonneg (by positivity) (prob_pos ..))
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left (prob_le (a.sub b) (a.sub c) hp) (by positivity : 0 ≤ (X:ℝ))).trans
  rw [pow_succ]
  exact_mod_cast Nat.mul_le_mul ((Nat.le_add_right X h).trans up) hr

lemma tail_error (s : Setup k j R) (a : Primes P) (hp : 0 < h) (hr : h ≤ R)
    (up : X+h ≤ R^(42*k)) :
    |∑ z ∈ tail P (R^(21*k)), bias X h z| ≤
      (R:ℝ)^(24*k+29) + (R:ℝ)^(24*k+1)*total^2 := by
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b:=∑ z ∈ tail P (R^(21*k)),
    (((occurrences X h z).card:ℝ) + (X:ℝ)*prob h z.1 z.2))
  · apply sum_le_sum
    intro z _
    rw [abs_bias]
    apply (abs_sub ..).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ ((occurrences X h z).card:ℝ)),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg X) (prob_pos ..))]
  rw [sum_add_distrib,← Nat.cast_sum]
  exact add_le_add (by exact_mod_cast tail_count s a hp hr up) (tail_main s a hp hr up)

def C : ℝ := 2+total^2
lemma Cpos : 0 < C := by unfold C;positivity

theorem finite_error (s : Setup k j R) (a : Primes P) (c : Covers P (X+h))
    (hp : 0 < h) (hr : h ≤ R) (up : X+h ≤ R^(42*k)) :
    |(count X h:ℝ) - X*product h P| ≤ C*(R:ℝ)^(24*k+29) := by
  have kp := s.kp
  have base : 1 ≤ (R:ℝ) := by exact_mod_cast s.pos
  have cap : tauCap (R^(21*k)) R :=
    fun n np e => s.tau n np (e.trans (Nat.pow_le_pow_right s.pos (by omega)))
  have lo := head_error a cap X h
  rw [Nat.cast_pow,← pow_succ] at lo
  have e : (count X h:ℝ) - X*product h P =
      ∑ z ∈ head P (R^(21*k)), bias X h z + ∑ z ∈ tail P (R^(21*k)), bias X h z := by
    rw [expand_count a c,expand_product,mul_sum,← sum_sub_distrib,head,tail,
      sum_filter_add_sum_filter_not]
    rfl
  rw [e]
  apply (abs_add_le ..).trans
  apply (add_le_add lo (tail_error s a hp hr up)).trans
  unfold C
  have u := pow_le_pow_right₀ base (show 21*k+1 ≤ 24*k+29 by omega)
  have v := pow_le_pow_right₀ base (show 24*k+1 ≤ 24*k+29 by omega)
  linarith [mul_le_mul_of_nonneg_right v (sq_nonneg total)]

end
end PairBound.Correlation
