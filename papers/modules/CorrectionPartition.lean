import CorrectionSplit

/-! If two disjoint events have errors at most η, any convex combination
of the first error and the negative of the second also costs at most η. -/
namespace Correction
open Finset Filter PrimeLawStatement PrimeLaw ScreenStatement CorrectionStatement
open scoped Classical Topology
noncomputable section

def rest (E F : Event) : Event := fun x => E x ∧ ¬ F x
def both (E F : Event) : Event := fun x => E x ∧ F x

lemma finite_part (E F : Event) (B : ℕ) :
    model B (rest E F) = model B E - model B (both E F) := by
  have g (x : ℕ → Prop) : DigitLocal.flag (rest E F x) =
      DigitLocal.flag (E x) - DigitLocal.flag (both E F x) := by
    by_cases a : E x <;> by_cases b : F x <;> simp [a,b,rest,both,DigitLocal.flag]
  simp only [as_tally,tally,g,sum_sub_distrib,sub_div]

lemma split_prob (E F : Event) : μ (rest E F) = μ E - μ (both E F) := by
  apply tendsto_nhds_unique (convergence _) (((convergence E).sub (convergence (both E F))).congr' ?_)
  exact Eventually.of_forall fun c => (finite_part E F c).symm

lemma split_rate (E F : Event) (k n : ℕ) :
    rate (rest E F) k n = rate E k n - rate (both E F) k n := by
  have g (x : ℕ → Prop) : Spread.flag (rest E F x) =
      Spread.flag (E x) - Spread.flag (both E F x) := by
    by_cases a : E x <;> by_cases b : F x <;> simp [a,b,rest,both,Spread.flag]
  simp only [rate,Screen.integral,g,sum_sub_distrib,sub_div]

lemma probability (E : Event) : 0 ≤ μ E ∧ μ E ≤ 1 :=
  ⟨ge_of_tendsto (convergence _) (Eventually.of_forall fun c => (bound c E).1),
    le_of_tendsto (convergence _) (Eventually.of_forall fun c => (bound c E).2)⟩

lemma center (x a y b u η : ℝ) (h : |x-a| ≤ η) (g : |(y-x)-(b-a)| ≤ η)
    (eq : a = b*u) (l : 0 ≤ u) (t : u ≤ 1) : |x-y*u| ≤ η := by
  rw [show x-y*u=(1-u)*(x-a)-u*((y-x)-(b-a)) by rw [eq];ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr t),abs_of_nonneg l]
  exact (add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t))
    (mul_le_mul_of_nonneg_left g l)).trans_eq (by ring)

theorem calibrate : calibration μ := by
  intro η k n close B E F
  have g := close (rest (low B E) (high B F))
  rw [split_prob,split_rate] at g
  obtain ⟨e,q⟩ := independent B E F
  rw [← e] at q
  exact center _ _ _ _ _ _ (close (joint B E F)) g q (probability _).1 (probability _).2

#print axioms calibrate
end
end Correction
