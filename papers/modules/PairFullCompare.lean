import PairFullRounding
import PairMirror
import PairSeriesStatement
import PairFiveConclusion

/-! A single comparison controls both signs. The input and all shifts
may vary with X. No parity constraint on primes or inputs is needed. -/
namespace PairFull
open Finset Real Filter WeightedGap PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section
variable {P H S : Finset ℕ} {k R T Y b N X n a c B : ℕ} {F : Test}

theorem general (ε : ℝ) (ep : 0 < ε) :
    ∃ γ : ℝ, 1 < γ ∧ comparison γ (5/8+ε) := by
  obtain ⟨m,hi⟩ := exists_nat_gt (22/ε)
  have mp : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hi)
  let k := 5*m
  let T := 3*(423*m)
  have kp : 1 ≤ k := by unfold k;omega
  have large : 0 < T := by unfold T;positivity
  have room : 3*T ≤ 2*(423*k) := by unfold T k;omega
  have same : ((↑(423*k:ℕ):ℝ)+T)*(5/8:ℝ) = ↑(423*k:ℕ) := by
    unfold T k
    push_cast
    ring
  have plus := PairMirror.positive (PairFourier.from_phase PairLocal.two_poles)
  have init := ready large room same PairInput.positive plus
  refine ⟨growth k, lt_add_of_pos_right _ (slack_bounds kp).1,
    uniform_at kp (by positivity) init same ?_⟩
  have low : m ≤ 423*k+T := by unfold k;omega
  have pay := (div_lt_iff₀ ep).mp hi
  have extra := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr low) ep.le
  rw [Nat.cast_add] at extra
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add]
  linarith only [same,pay,extra]

theorem two : PairSeries.compare := by
  intro ε ep
  obtain ⟨γ,gp,h⟩ := general ε ep
  obtain ⟨C,cp,ev⟩ := h 2 (by norm_num)
  refine ⟨C,cp,?_⟩
  filter_upwards [ev,eventually_ge_atTop 2] with X u xp
  intro P H b N F pr hc ax bp top outside score
  have l : 1 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by norm_num) (by simpa using xp)
  have m := one_le_rpow (show (1:ℝ) ≤ Nat.log 2 X by exact_mod_cast l) (show 0 ≤ γ by linarith)
  have hh : (H.card:ℝ) ≤ 2 := by exact_mod_cast hc
  exact u P H b N F pr ax (by linarith) outside top (by omega) score

#print axioms general
#print axioms two
end
end PairFull
