import LawExcess

/-! The complete finite law comparison. Each score receives exactly
the same certified allowance, uniformly in the set of test primes. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

theorem finite (s : Deck k j R) (pr : Primes P) (cap : ∀ a ∈ H, a ≤ R)
    (vscale : z ≤ 709*k) (lo : ∀ a ∈ H, R^z*a < b) (hi : b+N ≤ R^(709*k)+1)
    (nx : N ≤ R^(709*k)) (res : reserve (mask (R^z) H) P (slope k) ≤ R)
    (score : Bounded F 1) :
    |total 2 (mask (R^z) H) P b (range N) F - N*ideal 2 (mask (R^z) H) P F| ≤
      (R:ℝ)^(423*k+43) := by
  have rp := s.pos
  have big := s.big
  have a := approximate (funds s.kp rp nx) (Nat.pow_le_pow_right rp (by omega))
    score (mask_valid (R^z) H pr) b
  apply a.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left res (by positivity))
    (excess s pr cap vscale lo hi)).trans
  have g : (4:ℝ) ≤ R := by exact_mod_cast (le_trans (by decide : 4 ≤ 5760) big)
  have w : 1 ≤ (R:ℝ) := by linarith
  have t := pow_le_pow_right₀ w (by omega : 423*k+1+1 ≤ 423*k+42)
  rw [pow_succ' (R:ℝ) (423*k+42),mul_assoc,← pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (R:ℝ)^(423*k+42))]

open Filter

theorem dyadic {D : ℝ} (kp : 1 ≤ k) (dp : 0 ≤ D) :
    ∀ᶠ j : ℕ in atTop, ∀ (P H : Finset ℕ) (z b N : ℕ) (F : Test),
    Primes P → (∀ a ∈ H, a ≤ 2^j) → (H.card:ℝ) ≤ D*(j:ℝ)^growth (210*k) →
    z ≤ 709*(210*k) → (∀ a ∈ H, (2^j)^z*a < b) → b+N ≤ (2^j)^(709*(210*k))+1 →
    N ≤ (2^j)^(709*(210*k)) → Bounded F 1 →
    |total 2 (mask ((2^j)^z) H) P b (range N) F - N*ideal 2 (mask ((2^j)^z) H) P F| ≤
      ((2:ℝ)^j)^(423*(210*k)+43) := by
  filter_upwards [deck kp,sized (by omega : 1 ≤ 210*k) dp] with j s bound
  intro P H z b N F pr cap size e lo hi nx score
  have g := bound P (mask ((2^j)^z) H)
    (fun p _ => (Nat.cast_le.mpr (mask_card _ _ H)).trans size)
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow] at g ⊢
  exact finite s pr cap e lo hi nx g score

end
end PairBound.Law
