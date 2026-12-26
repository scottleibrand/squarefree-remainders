import PairFullTally

/-! The signed comparison uses the same expenditure and rounding
as the one-sided case. The shift set may lie on both sides. -/
namespace PairFull
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section
variable {P H S : Finset ℕ} {k R T Y b N X n a c B : ℕ} {F : Test}

def comparison (γ α : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (P H : Finset ℕ) (b N : ℕ) (F : Test), Primes P →
    (∀ a ∈ H, a ≤ X) → (H.card:ℝ) ≤ D*(Nat.log 2 X:ℝ)^γ →
    (∀ a ∈ H, a < b ∨ b+N ≤ a) → b+N ≤ X+1 → N ≤ X → Bounded F 1 →
      |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤ C*(X:ℝ)^α

theorem finite (step : Ready T (423*k) R) (pr : Primes P) (cap : H.card ≤ R)
    (ratio : ((↑(423*k:ℕ):ℝ)+T)*(5/8:ℝ) = ↑(423*k:ℕ))
    (small : ∀ a ∈ H, a ≤ R^(423*k+T)) (ok : ∀ a ∈ H, a < b ∨ b+N ≤ a) (hi : b+N ≤ R^(423*k+T)+1)
    (nx : N ≤ R^(423*k+T)) (res : reserve (mask 1 H) P (slope k) ≤ R)
    (score : Bounded F 1) :
    |total 2 (mask 1 H) P b (range N) F - N*ideal 2 (mask 1 H) P F| ≤
      (R:ℝ)^(423*k+22) := by
  have s := step.1
  have rp := s.one
  have := s.gap
  have big := s.rp
  have a := approximate (funds s.gap s.tp (by have := s.gap;have := s.tp;omega : 1 ≤ k)
    rp nx) (Nat.pow_le_pow_right rp (by omega)) score (mask_valid 1 H pr) b
  apply a.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left res (by positivity))
    (overflow step ratio pr cap small ok hi)).trans
  have g : (4:ℝ) ≤ R := by exact_mod_cast (le_trans (by decide : 4 ≤ 100) big)
  have w : 1 ≤ (R:ℝ) := by linarith
  have t := pow_le_pow_right₀ w (by omega : 423*k+1+1 ≤ 423*k+21)
  rw [pow_succ' (R:ℝ) (423*k+21),mul_assoc,← pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ (R:ℝ)^(423*k+21))]


variable {α : ℝ}

theorem uniform_at (kp : 1 ≤ k) (ap : 0 ≤ α)
    (init : ∀ᶠ R : ℕ in atTop, Ready T (423*k) R)
    (ratio : ((↑(423*k:ℕ):ℝ)+T)*(5/8:ℝ) = ↑(423*k:ℕ))
    (rate : ((423*k+22:ℕ):ℝ) ≤ ((423*k+T:ℕ):ℝ)*α) :
    comparison (growth k) α := by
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
  intro P H b N F pr loc size lo hi nx score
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
  have stage := (ready _ (jj.trans Nat.lt_two_pow_self.le)).1
  obtain ⟨bound,card⟩ := (ready _ jj).2
  have reserveBound := bound P (mask 1 H)
    (fun p _ => (Nat.cast_le.mpr (mask_card _ _ H)).trans sz)
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow] at reserveBound
  have hc : H.card ≤ 2^(j+1) := by exact_mod_cast sz.trans card
  have e := finite stage pr hc ratio (fun a ha => (loc a ha).trans xh.le) lo (by change b+N ≤ (2^(j+1))^M+1;omega)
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
end PairFull
