import BudgetPrefix
import BudgetSavings

/-! A budget equal to an arbitrarily small positive power of the block
size is enough. Polynomially many prefixes share one power saving. -/
namespace Budget
open Finset Filter Real BinaryLayer PowerStatement JointStatement ExceptionQuestion BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
open Probe (band total)
open scoped Classical
noncomputable section
variable {r k K h n j X : ℕ} {P : Finset ℕ} {a b c γ δ η ε M : ℝ}

open TowellAllStatement (pool)
open RosterStatement (exceptions)

lemma scale {x : ℝ} (xp : 1 ≤ x) (dp : 0 < δ) (ds : δ ≤ 1/4) :
    2*x / (x^δ)^(1-δ/4) + (2*x)^(28/43+δ/4) ≤ 4*x^(1-δ/2) := by
  have p : 0 < x := zero_lt_one.trans_le xp
  have a : 1-δ*(1-δ/4) ≤ 1-δ/2 := by nlinarith
  have b : 28/43+δ/4 ≤ 1-δ/2 := by linarith
  have c : (2:ℝ)^(28/43+δ/4) ≤ 2 :=
    rpow_le_self_of_one_le (by norm_num) (by linarith)
  have f : 2*x / (x^δ)^(1-δ/4) = 2*x^(1-δ*(1-δ/4)) := by
    rw [← rpow_mul p.le,rpow_sub p,rpow_one,mul_div_assoc]
  rw [f,mul_rpow (by norm_num) p.le]
  have w := mul_le_mul c (rpow_le_rpow_of_exponent_le xp b) (by positivity) (by norm_num)
  linarith only [w,rpow_le_rpow_of_exponent_le xp a]

lemma individual (ep : 0 < η) (dp : 0 < δ) (ds : δ ≤ 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop, ∀ S : Finset ℕ,
      ((exceptions (2^(h+1)) (pool (2^(h+1))) S η (((2:ℝ)^h)^δ)).card:ℝ)
        ≤ C*((2:ℝ)^h)^(1-δ/2) := by
  obtain ⟨C,cp,c⟩ := RosterStatement.result η ep (δ/4) (by positivity)
  obtain ⟨N,step⟩ := eventually_atTop.mp c
  refine ⟨C*4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with h hn
  intro S
  have one : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
  have pow : N ≤ (2:ℕ)^(h+1) := by have z : h+1 < 2^(h+1) := Nat.lt_two_pow_self;omega
  have cast : ((↑(2^(h+1):ℕ)):ℝ) = 2*(2:ℝ)^h := by push_cast;rw [pow_succ']
  have le : ((2:ℝ)^h)^δ ≤ ((↑(2^(h+1):ℕ)):ℝ) := by
    rw [cast]
    exact (rpow_le_self_of_one_le one (by linarith)).trans (by linarith)
  have z := step _ pow (pool (2^(h+1))) (fun _ m => (TowellComparison.pool_mem.mp m).2) S _
    (one_le_rpow one dp.le) le
  rw [cast] at z
  rw [mul_assoc]
  exact z.trans (mul_le_mul_of_nonneg_left (scale one dp ds) cp.le)

lemma polynomial (small : k ≤ K ∨ h-k ≤ K) :
    ((layer h k).card:ℝ) ≤ ((h:ℝ)+1)^K := by
  rw [layer_card,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_pow,Nat.cast_le]
  by_cases l : k ≤ h
  · rcases small with a|a
    · exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega : h ≤ h+1) k).trans
        (Nat.pow_le_pow_right (by omega) a))
    rw [← Nat.choose_symm l]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (by omega : h ≤ h+1) _).trans
      (Nat.pow_le_pow_right (by omega) a))
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  exact Nat.zero_le _

#print axioms scale
#print axioms individual
#print axioms polynomial
end
end Budget
