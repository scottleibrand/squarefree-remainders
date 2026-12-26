import PairFourierMass
import Mathlib.Tactic.FieldSimp

/-! Each divisor e costs at most the same quantity. This charges
the zero frequency once per divisor, allowed by the final estimate. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

open Real
variable {w : ℕ} {A : ℝ}

lemma budget (L K N : ℝ) (lp : 0 ≤ L) (kp : 0 ≤ K) (np : 0 < N)
    (ep : 0 < e) (ew : e ≤ w) (ap : 0 ≤ A) :
    A*N/√w*√e * (L*(L+N/e)) * (K*(K+N/e)) ≤
    N^2 * (L*K*A * (L*K/N + (N+L+K)/√w)) := by
  have e1 : (1:ℝ) ≤ e := by exact_mod_cast ep
  have wp := ep.trans_le ew
  have sp : 0 < √(w:ℝ) := by positivity
  have t : √(e:ℝ)*(N/e) ≤ N := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩) np.le
  have l : N/e ≤ N := div_le_self np.le e1
  have s : √(e:ℝ) ≤ √(w:ℝ) := sqrt_le_sqrt (by exact_mod_cast ew)
  calc
    _ = A*N/√w*(L*K) * (√e*(L*K)+√e*(N/e)*(N/e+L+K)) := by ring
    _ ≤ A*N/√w*(L*K) * (√w*(L*K)+N*(N+L+K)) := by gcongr
    _ = _ := by field_simp

def restrict (L : ℕ) (c : ZMod N) (e : ℕ) := if e ∣ c.val then amp L c else 0

lemma restrict_pos (L : ℕ) (c : ZMod N) (e : ℕ) : 0 ≤ restrict L c e := by
  unfold restrict
  split
  · exact amp_pos L c
  exact le_rfl

lemma restrict_mass (L : ℕ) (de : e ∣ N) :
    ∑ c : ZMod N, restrict L c e ≤ (L:ℝ)*(L+(N:ℝ)/e) := by
  simp only [restrict,← sum_filter]
  exact amp_mass de L

lemma one_divisor (dw : w ∣ N) (ap : 0 ≤ A) (L K : ℕ) (mem : e ∈ w.divisors) :
    (∑ d : ZMod N, ∑ c : ZMod N,
      A*N/√w*√e * restrict L c e * restrict K d e) ≤
    (N:ℝ)^2 * ((L:ℝ)*K*A * ((L:ℝ)*K/(N:ℝ) + ((N:ℝ)+L+K)/√w)) := by
  have ew := (Nat.mem_divisors.mp mem).1
  have de := ew.trans dw
  have np := NeZero.pos N
  have ep := Nat.pos_of_dvd_of_pos de np
  have wp := Nat.pos_of_dvd_of_pos dw np
  simp only [← sum_mul,← mul_sum]
  refine le_trans ?_ (budget _ _ _ (by positivity) (by positivity) (by positivity) ep
    (Nat.le_of_dvd wp ew) ap)
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (restrict_mass L de) (by positivity))
    (restrict_mass K de) (sum_nonneg (fun d _ => restrict_pos K d e)) (by positivity)

#print axioms one_divisor
end
end PairFourier
