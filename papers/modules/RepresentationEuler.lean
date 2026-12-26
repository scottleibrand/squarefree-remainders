import RepresentationCRT
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

/-! Identify the limiting mean, including the omission of the prime 2. -/
open scoped Topology

def inverseSquares : ℕ →*₀ ℝ where
  toFun n := 1 / (n:ℝ)^2
  map_zero' := by norm_num
  map_one' := by norm_num
  map_mul' a b := by simp [mul_pow,mul_comm]

lemma finite_product (ge : 2 ≤ B) :
    expected B = (4/3:ℝ) * ∏ p ∈ Nat.primesBelow (B+1), (1-inverseSquares p) := by
  have e : Nat.primesBelow (B+1) = insert 2 (primes B) := by
    ext p
    rw [Nat.mem_primesBelow,mem_insert,prime_mem]
    constructor
    · rintro ⟨le,pr⟩
      have := pr.two_le
      by_cases h : p = 2
      · exact Or.inl h
      exact Or.inr ⟨⟨pr,by omega⟩,by omega⟩
    rintro (rfl|⟨h,l⟩)
    · exact ⟨by omega,Nat.prime_two⟩
    exact ⟨by omega,h.1⟩
  have no : 2 ∉ primes B := fun h => (lt_irrefl _ (prime_mem.mp h).1.2)
  rw [e,prod_insert no,← mul_assoc]
  have eq : (4/3:ℝ)*(1-inverseSquares 2) = 1 := by norm_num [inverseSquares]
  rw [eq,one_mul]
  rfl

theorem expected_limit : Tendsto expected atTop (𝓝 (8/π^2)) := by
  have su : Summable (fun x => ‖inverseSquares x‖) := hasSum_zeta_two.summable.norm
  have e := EulerProduct.eulerProduct_completely_multiplicative su
  rw [show ∑' n, inverseSquares n = π^2/6 from hasSum_zeta_two.tsum_eq] at e
  have p := Real.pi_pos
  have f := ((e.inv₀ (by positivity)).comp (tendsto_add_atTop_nat 1)).const_mul (4/3:ℝ)
  rw [show (4/3:ℝ)*(π^2/6)⁻¹ = 8/π^2 by field_simp;ring] at f
  apply f.congr'
  filter_upwards [eventually_ge_atTop 2] with b h
  simp only [Function.comp_apply,prod_inv_distrib,inv_inv,finite_product h]

end
end Representation
