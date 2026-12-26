import PairMirrorEnergy

/-! Real-variable conversion of the two finite bounds. The split at
X^(7/24) is exactly the one used for equal orientations. -/
namespace PairMirror
open Finset Real
variable {X U V m : ℕ} {S : Finset (ℕ × ℕ)}

theorem small (xs : (1:ℝ) ≤ X) (vp : 0 < V) (vu : V ≤ U)
    (big : 64 ≤ (X:ℝ)^(1/30:ℝ)) (prod : (X:ℝ)^(5/8:ℝ) < 4*U*V)
    (top : (U:ℝ) ≤ (X:ℝ)^(1-(5/8:ℝ))) (vm : (V:ℝ) ≤ (X:ℝ)^(5/8-3/10:ℝ))
    (valid : ∀ p ∈ S, Row X U V m p.1 p.2) :
    (S.card:ℝ) ≤ 512*(X:ℝ)^(5/8:ℝ) := by
  have xp : (0:ℝ) < X := by linarith
  rcases le_or_gt (V:ℝ) ((X:ℝ)^(7/24:ℝ)) with lo|lo
  · have up := vp.trans_le vu
    have sh : 4*U < V^2 := by
      exact_mod_cast PairEnergy.small_short xs (by positivity) le_rfl big prod top
    have v2 : 2 ≤ V := by
      by_contra! e
      rw [show V = 1 by omega] at sh
      norm_num at sh
      omega
    have h := Nat.mul_le_mul_right (U^2) (low valid v2 sh)
    rw [mul_assoc V] at h
    have budget : (S.card:ℝ)*(U:ℝ)^2 ≤ V*(X:ℝ) :=
      by exact_mod_cast (h.trans (Nat.mul_le_mul_left V (Nat.div_mul_le_self X (U^2))))
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ((X:ℝ)^(5/8:ℝ))^2)
    calc
      _ ≤ (S.card:ℝ)*(4*U*V)^2 := by gcongr
      _ = 16*((S.card:ℝ)*U^2)*V^2 := by ring
      _ ≤ 512*((V:ℝ)*X)*V^2 := by gcongr; norm_num
      _ = 512*X*(V:ℝ)^3 := by ring
      _ ≤ 512*(X:ℝ)*((X:ℝ)^(7/24:ℝ))^3 := by gcongr
      _ = _ := by
        rw [mul_assoc, ← rpow_mul_natCast xp.le, ← rpow_mul_natCast xp.le, mul_assoc]
        conv_lhs => rhs; lhs; rw [← rpow_one (X:ℝ)]
        rw [← rpow_add xp, ← rpow_add xp]
        norm_num
  obtain ⟨Q,Z,maxZ,v4,qp,zp,short,gap,tiny,fits,cap⟩ :=
    PairEnergy.parameters xs vp vu le_rfl big top lo
  have raw := central valid v4 qp zp short gap tiny fits cap
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
  calc
    _ ≤ 128^4*(V:ℝ)^4*Z^6 := by exact_mod_cast raw
    _ ≤ 128^4*((X:ℝ)^(5/8-3/10:ℝ))^4*(2*(X:ℝ)^(1/5:ℝ))^6 := by gcongr
    _ = 128^4*2^6*((X:ℝ)^(5/8:ℝ))^4 := by
      rw [mul_pow 2, mul_mul_mul_comm _ _ (2^6), ← rpow_mul_natCast xp.le,
        ← rpow_mul_natCast xp.le, ← rpow_add xp, ← rpow_mul_natCast xp.le]
      norm_num
    _ ≤ _ := by
      rw [mul_pow 512]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms PairMirror.small
end PairMirror
