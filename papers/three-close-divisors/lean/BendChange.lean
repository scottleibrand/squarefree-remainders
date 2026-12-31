import BendClock
namespace TripleBend
open Tangent Real Set MeasureTheory Finset AiryClock
noncomputable section
variable {l : Rates} {v : ℝ}

lemma walkNN (p : ∀ i, 0 < l i) (s : ℝ) (n i : ℕ) (y : ℝ) :
    0 ≤ walk l s n i y := by
  induction n generalizing i y with
  | zero => exact (exp_pos _).le
  | succ n ih =>
    rw [walk]
    exact integral_nonneg fun z => mul_nonneg (AiryClock.nn (p i) z)
      (mul_nonneg (exp_pos _).le (ih _ _))

theorem change (hv : 0 < v) (p : ∀ i, 0 < l i)
    (A s : ℝ) (J n i : ℕ) (e : i+n=J) (last : l J=v) (x : ℝ) :
    scaled v (wall l A) (tip v s (level l A J)) n i x =
      meter v l i n (x-level l A i) * walk l s n i (x-level l A i) := by
  induction n generalizing i x with
  | zero =>
    rw [Nat.add_zero] at e
    subst i
    simp [scaled,mass,tip,meter,cost,walk,last,← exp_add]
  | succ n ih =>
    rw [volumeStep,walk,←integral_const_mul,
      show wall l A i - x = 1/l i-(x-level l A i) by rw [wall,stepLevel];ring]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [ih (i+1) (by omega),
      show x+z-level l A (i+1) = x-level l A i+(z-1/l i) by rw [stepLevel];ring,
      ←mul_assoc (gap v z),meterStep hv p]
    ring

lemma original (hv : 0 < v) (p : ∀ i, 0 < l i)
    (A s : ℝ) (J : ℕ) (last : l J=v) :
    v^J * mass (wall l A) (tip v s (level l A J)) J 0 =
      exp (-cost v l J + (v-l 0)*A) * walk l s J 0 A := by
  simpa [scaled,meter,show slide l 0 = l by ext;simp [slide],
    show slide (wall l A) 0 = wall l A by ext;simp [slide]] using
      change hv p A s J J 0 (zero_add _) last 0
end
end TripleBend
#print axioms TripleBend.original
