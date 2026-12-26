import LawFinite

/-! Remove the restriction to selected powers. Both the finite
prime set and the bounded statistic may vary with X. -/
namespace PairBound.Law
open Finset Real WeightedGap Correlation
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}

open Triple
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Filter
variable {D ε γ : ℝ}

def Compare (M : ℕ) (γ α : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Test), Primes P →
    (∀ a ∈ H, a^M ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
    (∀ a ∈ H, a < b) → b+N ≤ X+1 → N ≤ X → Bounded F 1 →
      |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤ C*(X:ℝ)^α

theorem uniform_at (kp : 1 ≤ k) (ap : 0 ≤ α)
    (rate : ((423*(210*k)+43:ℕ):ℝ) ≤ ((709*(210*k):ℕ):ℝ)*α) :
    Compare (709*(210*k)) (growth (210*k)) α := by
  intro D dp
  let K := 210*k
  let M := 709*K
  let E := 423*K+43
  let B := (2:ℕ)^M
  have mp : 0 < M := by unfold M K;omega
  have bp : 1 < B := Nat.one_lt_pow mp.ne' (by decide)
  have gp : 0 ≤ growth K := by unfold growth slack;positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (dyadic kp (by positivity : 0 ≤ D*(M:ℝ)^growth K))
  refine ⟨(2:ℝ)^E,by positivity,?_⟩
  have t (m : ℕ) : B^m = (2^m)^M := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X L
  intro P H b N F pr cap size lo hi nx score
  have xp : 0 < X := lt_of_lt_of_le (by positivity) L
  let j := Nat.log B X
  have top : X < B^(j+1) := Nat.lt_pow_succ_log_self bp X
  have jj : J ≤ j+1 := le_trans (Nat.le_log_of_pow_le bp L) (Nat.le_succ _)
  have xh := top.trans_eq (t (j+1))
  have hr (a) (ha : a ∈ H) : a ≤ 2^(j+1) :=
    (Nat.pow_le_pow_iff_left mp.ne').mp ((cap a ha).trans xh.le)
  have s : Nat.log 2 X ≤ M*(j+1) :=
    (Nat.log_lt_of_lt_pow xp.ne' (by rw [pow_mul];exact top : X < 2^(M*(j+1)))).le
  have sz : (H.card:ℝ) ≤ D*(M:ℝ)^growth K*((↑(j+1:ℕ):ℝ)^growth K) := by
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul]
    exact size.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr s) gp) dp.le)
  have e := hJ _ jj P H 0 b N F pr hr sz (Nat.zero_le _)
    (fun a ha => by simpa using lo a ha) (by change b+N ≤ (2^(j+1))^M+1;omega)
    (nx.trans xh.le) score
  rw [pow_zero] at e
  apply e.trans
  have lb : ((2:ℝ)^j)^M ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have w : ((2:ℝ)^j)^E ≤ (X:ℝ)^α := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb ap)
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  rw [pow_succ' (2:ℝ) j,mul_pow]
  exact mul_le_mul_of_nonneg_left w (by positivity)

theorem uniform (ep : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ γ : ℝ, 1 < γ ∧ Compare M γ (423/709+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ ep).mp (by linarith : 1/ε < k)
  refine ⟨709*(210*k),by omega,growth (210*k),?_,uniform_at kp.le (by positivity) ?_⟩
  · exact lt_add_of_pos_right _ (slack_bounds (by omega : 1 ≤ 210*k)).1
  push_cast
  linarith

end
end PairBound.Law
