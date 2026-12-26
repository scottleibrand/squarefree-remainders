import PairFourierInvert
import PairFourierSum
import PairCRT
import PairLocalAux

/-! The completed Fourier bound supplies the two-dimensional
square sieve, with the unnormalized pair-of-intervals kernel. -/
namespace PairFourier
open Finset PairCRT PairSieve
open scoped Classical
noncomputable section
variable {N e h p q L K : ℕ} [NeZero N] {t : ℤ} {W : Finset ℕ}

open Real

theorem complete (est : PairCRT.estimate) : PairSieve.Completion := by
  refine ⟨9,by norm_num,?_⟩
  intro h p q t W L K hp _ good ap aq pq _ _
  have pp := ap.1.pos
  have qp := aq.1.pos
  let : NeZero (h*p*q) := ⟨by positivity⟩
  have dw : core W ∣ h*p*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (core_dvd good) _) _
  have hm := grid L K dw (show (0:ℝ) ≤ 9*3^W.card by positivity)
    (completed (N:=h*p*q) h p q t) (by
      intro c d
      rw [Nat.cast_mul,Nat.cast_mul]
      exact est hp good ap aq pq c d)
  rw [pair_invert,norm_mul,norm_pow,norm_mul,norm_mul,Complex.norm_natCast,
    Complex.norm_natCast,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    Nat.cast_mul,Nat.cast_mul] at hm
  exact le_of_mul_le_mul_left hm (by positivity)

theorem from_phase (law : PairLocal.weil) : PairSieve.Completion := by
  obtain ⟨a,u⟩ := PairLocal.result law
  exact complete (PairCRT.result a u)

#print axioms complete
#print axioms from_phase
end
end PairFourier
