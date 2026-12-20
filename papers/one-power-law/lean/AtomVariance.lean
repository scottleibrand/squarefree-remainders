import AtomNoise

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! Cauchy--Schwarz on the sum of the centered indicators.
The observable can be any function with values in [-1,1]. -/

def fluct (A : ℕ → Finset ℕ) (J : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ J, w p * noise A p n

theorem second_moment (sel : J ⊆ primes B)
    (sub : ∀ p ∈ J, A p ⊆ range (p^2)) (w : ℕ → ℝ) (wd : ∀ p ∈ J, |w p| ≤ 1) :
    ∑ n ∈ range (modulus B), (fluct A J w n)^2 ≤ (modulus B:ℝ)*energy A J := by
  simp only [fluct,sq,sum_mul_sum]
  rw [sum_comm,energy,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sum_comm,sum_eq_single_of_mem p hp]
  · simp_rw [show ∀ n, w p * noise A p n * (w p * noise A p n) =
        (w p)^2*(noise A p n*noise A p n) from fun n => by ring]
    rw [← mul_sum,diagonal (sel hp) (sub p hp)]
    refine mul_le_of_le_one_left (mul_nonneg (by positivity)
      (variance_nonneg (sub p hp) (prime_mem.mp (sel hp)).1.1.pos)) ?_
    nlinarith [abs_le.mp (wd p hp)]
  intro q hq ne
  have eq (n : ℕ) : w p * noise A p n * (w q * noise A q n) =
      (w p * w q)*(noise A p n*noise A q n) := by ring
  simp_rw [eq]
  rw [← mul_sum,orthogonal (sel hp) (sel hq) ne (sub p hp),mul_zero]

theorem covariance (sel : J ⊆ primes B)
    (sub : ∀ p ∈ J, A p ⊆ range (p^2)) (w : ℕ → ℝ) (wd : ∀ p ∈ J, |w p| ≤ 1)
    (g : ℕ → ℝ) (gd : ∀ n, |g n| ≤ 1) :
    |∑ n ∈ range (modulus B), g n * fluct A J w n| ≤
      (modulus B:ℝ)*√(energy A J) := by
  have ge : 0 ≤ energy A J := sum_nonneg fun p hp =>
    variance_nonneg (sub p hp) (prime_mem.mp (sel hp)).1.1.pos
  have up : ∑ n ∈ range (modulus B), (g n)^2 ≤ (modulus B:ℝ) := by
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun n _ => ?_).trans_eq (by simp)
    nlinarith [abs_le.mp (gd n)]
  have bd := (sum_mul_sq_le_sq_mul_sq (range (modulus B)) g (fluct A J w)).trans
    (mul_le_mul up (second_moment sel sub w wd)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt ge]
  exact bd.trans_eq (by ring)

end
end LocalLaw
