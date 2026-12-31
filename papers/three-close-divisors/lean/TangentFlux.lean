import TangentPath
namespace Tangent
open Real MeasureTheory Finset
noncomputable section

def touch (b : Wall) (t : ℝ) (V : ℝ → ℝ) (n i : ℕ) :=
  past b t i (b i) * suffix b V n i (b i)

def carry (b : Wall) (t : ℝ) (V : ℝ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => ∫ x in Set.Ioi (b (j+1)), past b t j x * suffix b V n (j+1) x

variable {v η : ℝ} {V : ℝ → ℝ} {b : Wall}
  (h : EndLaw v η V) (order : Monotone b) (t : ℝ)

lemma touchNN (h : EndLaw v η V) (n i : ℕ) : 0 ≤ touch b t V n i :=
  mul_nonneg ((pastEnv b t h.up i).nn _) ((suffixEnv b h n i).nn _)

include h order

theorem carryStep (n j : ℕ) (hj : j < n) :
    touch b t V n j + carry b t V n j ≤ carry b t V n (j+1) := by
  cases j with
  | zero =>
    have u := suffixEnv b h n 1
    have p := pastEnv b t h.up 0
    rw [touch,carry,add_zero,carry,suffixStep b V hj,after,
      max_eq_left (order (Nat.zero_le _)),← integral_const_mul]
    apply setIntegral_mono_on ((u.tail h.down _).const_mul _)
      (prodInt p u h.room _) measurableSet_Ioi
    intro x hx
    exact mul_le_mul_of_nonneg_right (pastMono b t 0
      ((order (Nat.zero_le _)).trans (le_of_lt hx))) (u.nn _)
  | succ j =>
    rw [touch,carry,carry,suffixStep b V hj,past]
    exact (flux (pastEnv b t h.up _) (suffixEnv b h _ _) h.up h.down h.room
      (order (Nat.le_succ j)) (order (Nat.le_succ (j+1)))).le

theorem carryPast (n j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, touch b t V n i ≤ carry b t V n j := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    rw [sum_range_succ,add_comm]
    exact (add_le_add le_rfl (ih (by omega))).trans (carryStep h order t n j hj)

theorem lastCost (n : ℕ) :
    touch b t V n n + carry b t V n n ≤ (v+η) * Z b t V n := by
  have hp : 0 < v+η := by linarith [h.gap,h.pos]
  cases n with
  | zero =>
    have p := pastEnv b t h.up 0
    rw [touch,suffixEnd,carry,add_zero,Z]
    apply (mul_le_mul_of_nonneg_left (h.endCost _) (p.nn _)).trans
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hp.le
    rw [← integral_const_mul]
    apply setIntegral_mono_on ((h.env.tail h.down _).const_mul _)
      (prodInt p h.env h.room _) measurableSet_Ioi
    exact fun _ hx => mul_le_mul_of_nonneg_right (pastMono b t 0 (le_of_lt hx)) (h.nn _)
  | succ j =>
    let c := b (j+1)
    have f := pastEnv b t h.up j
    have g := h.env.right h.down c
    have e : Z b t V (j+1) = before (b j) (past b t j) c * after c V c +
        ∫ x in Set.Ioi c, past b t j x * after c V x :=
      (flux f h.env h.up h.down h.room (order (Nat.le_succ j)) le_rfl).symm
    rw [touch,carry,suffixEnd,e,mul_add]
    apply add_le_add
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ ((pastEnv b t h.up (j+1)).nn _)
      rw [after,max_self]
      exact h.endCost _
    rw [← integral_const_mul]
    apply setIntegral_mono_on (prodInt f h.env h.room _)
      ((prodInt f g h.room _).const_mul _) measurableSet_Ioi
    intro x hx
    rw [mul_left_comm (v+η),after,max_eq_right (le_of_lt hx)]
    exact mul_le_mul_of_nonneg_left (h.endCost x) (f.nn _)

/-- The total of all the one-sided boundary densities is bounded
relative to survival, uniformly in the horizon. -/
theorem boundaryCost (n : ℕ) :
    ∑ i ∈ range (n+1), touch b t V n i ≤ (v+η) * Z b t V n := by
  rw [sum_range_succ,add_comm]
  exact (add_le_add le_rfl (carryPast h order t n n le_rfl)).trans (lastCost h order t n)

end
end Tangent
#print axioms Tangent.carryStep
#print axioms Tangent.boundaryCost
