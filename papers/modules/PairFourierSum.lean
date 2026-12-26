import PairFourierCost

/-! Sum over all possible common divisors of the two frequencies
and the squarefree core. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

open Real
variable {w : ℕ} {A : ℝ}

lemma rearrange (f : ℕ → ZMod N → ZMod N → ℝ) (S : Finset ℕ) :
    ∑ d, ∑ c, ∑ e ∈ S, f e c d = ∑ e ∈ S, ∑ d, ∑ c, f e c d := by
  rw [sum_comm (s:=S)]
  exact sum_congr rfl fun _ _ => sum_comm

lemma grid (L K : ℕ) (dw : w ∣ N) (ap : 0 ≤ A) (F : ZMod N → ZMod N → ℂ)
    (est : ∀ c d, ∃ e, e ∣ w ∧ e ∣ c.val ∧ e ∣ d.val ∧
      ‖F c d‖ ≤ A*(N:ℝ)/√w*√e) :
    ‖∑ d, (∑ c, F c d * (amp L c:ℂ)) * (amp K d:ℂ)‖ ≤
    (N:ℝ)^2 * ((L:ℝ)*K*(A*w.divisors.card) * ((L:ℝ)*K/N + ((N:ℝ)+L+K)/√w)) := by
  have np := NeZero.pos N
  have wp := Nat.pos_of_dvd_of_pos dw np
  let cost (e : ℕ) (c d : ZMod N) :=
    A*N/√w*√e * restrict L c e * restrict K d e
  have aux (c d : ZMod N) : ‖F c d * (amp L c:ℂ) * (amp K d:ℂ)‖ ≤
      ∑ e ∈ w.divisors, cost e c d := by
    obtain ⟨e,dw',dc,dd,h⟩ := est c d
    have pos (i) (_ : i ∈ w.divisors) : 0 ≤ cost i c d :=
      mul_nonneg (mul_nonneg (by positivity) (restrict_pos L c i)) (restrict_pos K d i)
    apply le_trans _ (single_le_sum pos (Nat.mem_divisors.mpr ⟨dw',wp.ne'⟩))
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_pos L c),
      abs_of_nonneg (amp_pos K d),cost,restrict,ite_eq_left dc,ite_eq_left dd]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (amp_pos L c))
      (amp_pos K d)
  simp only [sum_mul]
  calc
    _ ≤ ∑ d, ∑ c, ∑ e ∈ w.divisors, cost e c d := by
      apply le_trans (norm_sum_le _ _)
      refine sum_le_sum fun d _ => le_trans (norm_sum_le _ _) ?_
      exact sum_le_sum fun c _ => aux c d
    _ = ∑ e ∈ w.divisors, ∑ d, ∑ c, cost e c d := rearrange cost _
    _ ≤ ∑ _ ∈ w.divisors, (N:ℝ)^2 * ((L:ℝ)*K*A*((L:ℝ)*K/N+((N:ℝ)+L+K)/√w)) :=
      sum_le_sum (fun _ m => one_divisor dw ap L K m)
    _ = _ := by rw [sum_const,nsmul_eq_mul];ring

#print axioms grid
end
end PairFourier
