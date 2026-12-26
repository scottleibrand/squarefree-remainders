import PrimeLawStep

/-! The event of seeing at least one new prime achieves the variation
distance between any two finite cutoffs. -/
namespace PrimeLaw
open Finset PrimeLawStatement ScreenStatement
open scoped Classical
noncomputable section
variable {A B : ℕ}

lemma convex (x y z a t : ℝ) (old : |x-z| ≤ a) (y0 : 0 ≤ y) (y1 : y ≤ 1)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    |(1-t)*x + t*y - z| ≤ (1-t)*a+t := by
  have u : |y-z| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have l : 0 ≤ 1-t := by linarith
  rw [show (1-t)*x+t*y-z=(1-t)*(x-z)+t*(y-z) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg t0]
  exact add_le_add (mul_le_mul_of_nonneg_left old l)
    ((mul_le_mul_of_nonneg_left u t0).trans_eq (mul_one t))

theorem finite_error (h : A ≤ B) : model B (alarm A) = 1-retain B/retain A ∧
    ∀ E : Event, |model B E - model A E| ≤ model B (alarm A) := by
  induction B, h using Nat.le_induction with
  | base =>
    rw [absent,div_self (retain_pos A).ne']
    simp
  | @succ B h ih =>
    by_cases g : 2 < B+1 ∧ (B+1).Prime
    · constructor
      · rw [on g,present h,ih.1,more g]
        ring
      intro E
      rw [on g,on g,present h,mul_one]
      apply convex _ _ _ _ _ (ih.2 E) (bound _ _).1 (bound _ _).2 (bound _ _).1
        (bound _ _).2 (by positivity)
      apply (div_le_one (by positivity)).mpr
      have t : 0 ≤ (B:ℝ) := by positivity
      nlinarith
    have r : retain (B+1) = retain B := by rw [retain,skipped g];rfl
    simp only [off (skipped g),r]
    exact ih

lemma apart (h : A ≤ B) (E : Event) :
    |model B E - model A E| ≤ 1-retain B/retain A := by
  obtain ⟨eq,f⟩ := finite_error h
  exact (f E).trans_eq eq

#print axioms finite_error
end
end PrimeLaw
