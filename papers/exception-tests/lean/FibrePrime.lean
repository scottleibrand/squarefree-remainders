import FibreMaynard

/-! The fixed prime-class test. Maynard's lower bound is the only external prime-distribution input. -/
namespace ShiftGap.Price.Fibre
open Finset Real Branch Filter Early PairBound
open scoped Classical Topology
noncomputable section

variable {s t u Q A F : Finset ℕ} {n m X T L B q p j a b r d c i k : ℕ} {ε δ β C : ℝ} {S : ℕ → Prop}

lemma rich_prime (h : maynard) : rich Nat.Prime := by
  intro δ dp
  have ep : 0 < δ/2 := by linarith
  obtain ⟨Q,hq,C,cp,main⟩ := h _ ep
  filter_upwards [lift_small Q,log_cost ep (show 0 < C*2^Q by positivity)] with L lift big
  intro m a d mp bound lt u
  obtain ⟨q,dv,low,v,b,cop⟩ := lift m a d mp bound u
  have lo := Nat.le_of_dvd (show 0 < q by omega) dv
  have lower := main L q a low b (below u d) (lt.trans_le lo) cop
  have e : (q.totient:ℝ) ≤ 2^Q*m := by exact_mod_cast (Nat.totient_le q).trans v
  have f : (q:ℝ)^(δ/2) ≤ size L (δ/2) :=
    rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.le_self_pow (by decide : 8 ≠ 0) q).trans b) ep.le
  have z : 0 ≤ log ((2:ℝ)^L) := log_nonneg (one_le_pow₀ (by norm_num))
  have g := (show ((drawn Nat.Prime (2^L) q a).card:ℝ) ≤ (drawn Nat.Prime (2^L) m a).card
    by exact_mod_cast lift_count Nat.Prime dv (2^L) a)
  have pos := size_pos L (δ/2)
  have finish : (2:ℝ)^L ≤ (drawn Nat.Prime (2^L) m a).card * m * size L δ := by
    calc
      _ ≤ _ := lower
      _ ≤ C*size L (δ/2)*(2^Q*m)*log ((2:ℝ)^L)*(drawn Nat.Prime (2^L) m a).card := by gcongr
      _ = (drawn Nat.Prime (2^L) m a).card*m*size L (δ/2)*(C*2^Q*log ((2:ℝ)^L)) := by ring
      _ ≤ (drawn Nat.Prime (2^L) m a).card*m*size L (δ/2)*size L (δ/2) :=
        mul_le_mul_of_nonneg_left big (by positivity)
      _ = _ := by rw [mul_assoc _ (size _ _) (size _ _),← add,add_halves]
  rw [size_sub,div_le_iff₀ (by positivity : 0 < (m:ℝ)),div_le_iff₀ (size_pos ..)]
  exact finish

theorem prime_test (h : maynard) (hc : c.Coprime 36) :
    saving ↔ improves (target Nat.Prime c) :=
  equivalence hc (rich_prime h)

theorem prime_seven (h : maynard) :
    saving ↔ improves (target Nat.Prime 7) := prime_test h (by decide)

theorem prime_exponents (h : maynard) (hc : c.Coprime 36) (g : 15/16 ≤ β) :
    exponent Law.Far.failure β ↔ exponent (target Nat.Prime c) β :=
  same_exponents hc (rich_prime h) g

end
end ShiftGap.Price.Fibre
