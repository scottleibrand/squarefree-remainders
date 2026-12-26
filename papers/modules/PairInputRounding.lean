import PairInputFinite

/-! Dyadic rounding of the input interval. For X between consecutive
powers of 2^(423k+T), apply the finite comparison at the larger
power and absorb the one-step ratio in the implied constant. -/
namespace PairInput
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section

variable {k T : ℕ} {D α : ℝ}

theorem uniform_at (kp : 1 ≤ k) (ap : 0 ≤ α)
    (init : ∀ᶠ R : ℕ in atTop, Grid T (423*k) R ∧ PositiveAt T (423*k) R)
    (rate : ((423*k+22:ℕ):ℝ) ≤ ((423*k+T:ℕ):ℝ)*α) :
    Compare 1 (growth k) α := by
  intro D dp
  let M := 423*k+T
  let E := 423*k+22
  let B := (2:ℕ)^M
  have mp : 0 < M := by unfold M;omega
  have bp : 1 < B := Nat.one_lt_pow mp.ne' (by decide)
  have gp : 0 ≤ growth k := by unfold growth slack;positivity
  have qp : 0 < D*(M:ℝ)^growth k := by positivity
  obtain ⟨J,ready⟩ := eventually_atTop.mp
    (init.and ((sized kp qp.le).and (Far.few qp kp)))
  refine ⟨(2:ℝ)^E,by positivity,?_⟩
  have t (m : ℕ) : B^m = (2^m)^M := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  filter_upwards [eventually_ge_atTop (B^J)] with X L
  intro P H b N F pr _ size lo hi nx score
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
  obtain ⟨grid,pair⟩ := (ready _ (jj.trans Nat.lt_two_pow_self.le)).1
  obtain ⟨bound,card⟩ := (ready _ jj).2
  have reserveBound := bound P (mask 1 H)
    (fun p _ => (Nat.cast_le.mpr (mask_card _ _ H)).trans sz)
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow] at reserveBound
  have hc : H.card ≤ 2^(j+1) := by exact_mod_cast sz.trans card
  have e := PairInput.finite grid pr hc pair lo (by change b+N ≤ (2^(j+1))^M+1;omega)
    (nx.trans xh.le) reserveBound score
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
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

#print axioms uniform_at
end
end PairInput
