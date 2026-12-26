import FarDyadic

/-! Uniform distribution of the vector of prime-square observations at arbitrary shifts. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

variable {D ε γ : ℝ}

theorem uniform_at (kp : 1 ≤ k) (ap : 0 ≤ α)
    (init : ∀ᶠ R : ℕ in atTop, Grid T (423*k) R ∧ Method T (423*k) R)
    (rate : ((423*k+22:ℕ):ℝ) ≤ ((423*k+T:ℕ):ℝ)*α) :
    Compare 1 (growth k) α := by
  intro D dp
  let M := 423*k+T
  let E := 423*k+22
  let B := (2:ℕ)^M
  have mp : 0 < M := by unfold M;omega
  have bp : 1 < B := Nat.one_lt_pow mp.ne' (by decide)
  have gp : 0 ≤ growth k := by unfold growth slack;positivity
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (dyadic kp (by positivity : 0 < D*(M:ℝ)^growth k) init)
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
  have s : Nat.log 2 X ≤ M*(j+1) :=
    (Nat.log_lt_of_lt_pow xp.ne' (by rw [pow_mul];exact top : X < 2^(M*(j+1)))).le
  have sz : (H.card:ℝ) ≤ D*(M:ℝ)^growth k*((↑(j+1:ℕ):ℝ)^growth k) := by
    rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul]
    exact size.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr s) gp) dp.le)
  have e := hJ _ jj P H b N F pr sz lo
    (by change b+N ≤ (2^(j+1))^M+1;omega) (nx.trans xh.le) score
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
    ∃ γ : ℝ, 1 < γ ∧ Compare 1 γ (28/43+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1+1/ε)
  have le : (1:ℝ) < k := lt_trans (lt_add_of_pos_right _ (by positivity)) hk
  have kp : 1 < k := by exact_mod_cast le
  have hi := (div_lt_iff₀ ep).mp (by linarith : 1/ε < k)
  refine ⟨growth (28*k),?_,uniform_at (by omega) (by positivity)
    (setup (by omega : 0 < 15*(423*k)) (by omega)) ?_⟩
  · exact lt_add_of_pos_right _ (slack_bounds (by omega : 1 ≤ 28*k)).1
  push_cast
  linarith

end
end PairBound.Law.Far
