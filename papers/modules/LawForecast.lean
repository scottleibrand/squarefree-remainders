import LawRunSum

/-! A common absolute error for all long-run events and all sufficiently large prime cutoffs. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Filter
open scoped Topology
namespace Runs
variable {L M : ℕ} {ε γ : ℝ}

def Estimate (M : ℕ) (β C : ℝ) :=
  ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 1 ≤ L → (2^L)^M ≤ X → ∀ T : ℕ, X ≤ T →
    |(Branch.count X (actual L):ℝ) - X*forecast L T| ≤ C*(X:ℝ)^β

lemma cutoff {β : ℝ} (h : 1/2 ≤ β) (m : 2 ≤ M) (cap : (2^L)^M ≤ X) :
    (2:ℝ)^L ≤ (X:ℝ)^β := by
  have e : ((2:ℝ)^L)^2 ≤ X := by
    exact_mod_cast (Nat.pow_le_pow_right (by positivity) m).trans cap
  have a : (1:ℝ) ≤ X := (one_le_pow₀ (one_le_pow₀ (by norm_num))).trans e
  apply le_trans _ (rpow_le_rpow_of_exponent_le a h)
  apply le_trans _ (rpow_le_rpow (by positivity) e (by norm_num : (0:ℝ) ≤ 1/2))
  rw [← Real.rpow_natCast_mul (by positivity)]
  norm_num

theorem estimate (ep : 0 < ε) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ C : ℝ, 0 < C ∧ Estimate M (423/709+ε) C := by
  obtain ⟨M,mp,γ,gp,ok⟩ := uniform ep
  obtain ⟨C,cp,h⟩ := ok 3 (by norm_num)
  refine ⟨M+2,by omega,C+1,by positivity,?_⟩
  filter_upwards [h] with X step
  intro L lp cap T xt
  have lx := (Nat.le_self_pow (by omega : M+2 ≠ 0) _).trans cap
  have shift (a) (ha : a ∈ cuts L) : a^M ≤ X :=
    (Nat.pow_le_pow_left (legal lp ha) M).trans ((Nat.pow_le_pow_right
      (by positivity) (by omega : M ≤ M+2)).trans cap)
  have small := cutoff (by linarith : (1:ℝ)/2 ≤ 423/709+ε) (by omega : 2 ≤ M+2) cap
  have e := step (primes T) (cuts L) (2^L+1) (X-2^L) (score L) (primes_ok T)
    shift (size gp.le lp lx) (fun a ha => Nat.lt_succ_of_le (legal lp ha))
    (by omega) (Nat.sub_le ..) (score_ok L)
  rw [← actual_sum lp lx xt,Nat.cast_sub lx,Nat.cast_pow,Nat.cast_ofNat] at e
  have bound : |forecast L T| ≤ 1 :=
    ideal_le (mask_valid 1 (cuts L) (primes_ok T)) (score_ok L)
  have w : |(2:ℝ)^L*forecast L T| ≤ (X:ℝ)^(423/709+ε) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^L)]
    exact (mul_le_of_le_one_right (by positivity) bound).trans small
  rw [add_mul,one_mul]
  refine le_trans (le_of_eq ?_) ((abs_sub ..).trans (add_le_add e w))
  unfold forecast
  congr 1
  ring

end Runs

end
end PairBound.Law
