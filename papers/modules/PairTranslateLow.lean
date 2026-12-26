import PairTranslateShort

/-! An elementary count up to V = X^(7/24). -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}
open Filter Real
variable {β : ℝ}

lemma small_short {x u v : ℝ} (xs : 1 ≤ x) (up : 0 < u) (b : 5/8 ≤ β)
    (big : 64 ≤ x^(1/30:ℝ)) (prod : x^β < 4*u*v) (top : u ≤ x^(1-β)) :
    4*u < v^2 := by
  have xp : 0 < x := by linarith
  have h := big.trans (rpow_le_rpow_of_exponent_le xs (show (1:ℝ)/30 ≤ 1/8 by norm_num))
  have hu := top.trans (rpow_le_rpow_of_exponent_le xs (show 1-β ≤ 3/8 by linarith))
  have l := (rpow_le_rpow_of_exponent_le xs b).trans_lt prod
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 16*u^2)
  calc
    4*u*(16*u^2) = 64*u^3 := by ring
    _ ≤ x^((1:ℝ)/8)*(x^((3:ℝ)/8))^3 :=
      mul_le_mul h (pow_le_pow_left₀ up.le hu 3) (by positivity) (by positivity)
    _ = (x^((5:ℝ)/8))^2 := by
      rw [← rpow_mul_natCast xp.le,← rpow_add xp,← rpow_mul_natCast xp.le]
      norm_num
    _ < (4*u*v)^2 := by gcongr
    _ = _ := by ring

lemma low_bound (xs : (1:ℝ) ≤ X) (vp : 0 < V) (uv : V ≤ U) (b : 5/8 ≤ β)
    (big : 64 ≤ (X:ℝ)^(1/30:ℝ)) (prod : (X:ℝ)^β < 4*U*V) (top : (U:ℝ) ≤ (X:ℝ)^(1-β))
    (lo : (V:ℝ) ≤ (X:ℝ)^(7/24:ℝ))
    (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2) :
    (S.card:ℝ) ≤ 16*(X:ℝ)^β := by
  have xp : (0:ℝ) < X := by linarith
  have up := vp.trans_le uv
  have sh : 4*U < V^2 := by exact_mod_cast small_short xs (by positivity) b big prod top
  have v2 : 2 ≤ V := by
    by_contra! e
    have one : V = 1 := by omega
    rw [one] at sh
    norm_num at sh
    omega
  have h := Nat.mul_le_mul_right (U^2) (low_count valid v2 sh)
  rw [mul_assoc V] at h
  have h' : (S.card:ℝ)*(U:ℝ)^2 ≤ V*(X:ℝ) :=
    by exact_mod_cast (h.trans (Nat.mul_le_mul_left V (Nat.div_mul_le_self X (U^2))))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((X:ℝ)^β)^2)
  calc
    _ ≤ (S.card:ℝ)*(4*U*V)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) prod.le 2) (by positivity)
    _ = 16*((S.card:ℝ)*U^2)*V^2 := by ring
    _ ≤ 16*((V:ℝ)*X)*V^2 := by gcongr
    _ = 16*(X:ℝ)*V^3 := by ring
    _ ≤ 16*(X:ℝ)*((X:ℝ)^(7/24:ℝ))^3 := by gcongr
    _ = 16*(X:ℝ)^(15/8:ℝ) := by
      rw [← rpow_mul_natCast xp.le,mul_assoc]
      congr 1
      conv_lhs => lhs; rw [← rpow_one (X:ℝ)]
      rw [← rpow_add xp]
      norm_num
    _ ≤ _ := by
      rw [mul_assoc,← rpow_mul_natCast xp.le,← rpow_add xp]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le xs (by norm_num;linarith))
        (by norm_num)

#print axioms low_bound
end
end PairEnergy
