import LogTransfer
import TauLimit

/-! Explicit beta coefficients and the vanishing prime-power discrepancy. -/
open Filter Topology Finset ArithmeticFunction
noncomputable section
namespace PrimeLogs
open DivisorMean

/-- Weight of the first part of a convolution after taking k log derivatives. -/
def L : ℕ → AF
  | 0 => Λ
  | k+1 => D (L k)

theorem L_apply (k n : ℕ) : L k n = Real.log n ^ k * Λ n := by
  induction k with
  | zero => simp [L]
  | succ k ih => rw [L, D_apply, ih, pow_succ']; ring

lemma L_nn (k : ℕ) : NN (L k) := by
  intro n
  rw [L_apply]
  exact mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) vonMangoldt_nonneg

def beta (k d : ℕ) : ℝ :=
  (k.factorial:ℝ) * d.factorial / (d+k+1).factorial

@[simp] lemma beta_zero (d : ℕ) : beta 0 d = 1 / ((d:ℝ)+1) := by
  rw [beta,Nat.add_zero,Nat.factorial_succ]
  push_cast
  rw [Nat.factorial_zero,Nat.cast_one,one_mul]
  field_simp

lemma beta_step (k d : ℕ) : beta k d - beta k (d+1) = beta (k+1) d := by
  unfold beta
  rw [show d+1+k = d+k+1 by omega, show d+(k+1) = d+k+1 by omega,
      Nat.factorial_succ (d+k+1),Nat.factorial_succ d,Nat.factorial_succ k]
  push_cast
  field_simp
  ring

theorem Mean.higher {f : AF} {d : ℕ} {a : ℝ} (hf : Mean f d a) (hn : NN f)
    (hd : 1 ≤ d) (k : ℕ) : Mean (L k*f) (d+k+1) (a * beta k d) := by
  induction k generalizing f d with
  | zero =>
    rw [L, Nat.add_zero,beta_zero,mul_one_div]
    exact hf.mangoldt hd
  | succ k ih =>
    have t := (ih hf hn hd).der ((L_nn k).mul hn)
    rw [D_mul] at t
    have u := ih (hf.der hn) hn.der (by omega)
    rw [show d+1+k = d+k+1 by omega] at u
    rw [L,show d+(k+1) = d+k+1 by omega, ← beta_step, mul_sub]
    exact t.diff u

def T : AF := (Z*Z).pmul (Z*Z)

lemma T_apply (n : ℕ) : T n = (n.divisors.card:ℝ)^2 := by
  rw [T,pmul_apply,tau_apply,sq]

lemma T_nn : NN T := fun n => by rw [T_apply]; exact sq_nonneg _

lemma T_mean : Mean T 3 (1/Real.pi^2) := by
  unfold Mean summ
  simp_rw [T_apply]
  exact tau_square_real

def excess : AF := (4:ℝ) • (Λ*T) - D T

lemma excess_apply (n : ℕ) : excess n = 4*(Λ*T) n - Real.log n*T n := rfl

theorem excess_mean : Mean excess 4 0 := by
  have h : Mean (excess + D T) 4 (1/Real.pi^2) := by
    rw [excess, sub_add_cancel]
    have t := (T_mean.mangoldt (by decide)).scale 4
    convert t using 1
    norm_num
    ring
  simpa only [sub_self] using h.diff (T_mean.der T_nn)

#print axioms beta_step
#print axioms Mean.higher
#print axioms excess_mean

end PrimeLogs
