import TangentFlux
namespace Tangent
open Real MeasureTheory Set Filter
noncomputable section
variable {v η : ℝ} {b : Wall} {V : ℝ → ℝ}

structure Barrier (v η : ℝ) (b : Wall) : Prop where
  small : 0 < η
  cap : v ≤ 1
  mono : Monotone b
  support : ∀ i, ∃ r : ℝ, 2*η ≤ r ∧ r ≤ v ∧
    ∀ j, b j ≤ b i + ((j:ℝ) - i)*r⁻¹

lemma Barrier.drop (a : Barrier v η b) (k : ℕ) :
    Barrier v η (fun j => b (k+j)) := by
  refine ⟨a.small,a.cap,fun i j h => a.mono (by omega),fun i => ?_⟩
  obtain ⟨r,lo,hi,h⟩ := a.support (k+i)
  refine ⟨r,lo,hi,fun j => ?_⟩
  have z := h (k+j)
  push_cast at z
  rwa [add_sub_add_left_eq_sub] at z

lemma pastLine (t : ℝ) {r B : ℝ} (hr : 0 < r) (i : ℕ)
    (start : t ≤ B-(i:ℝ)*r⁻¹)
    (line : ∀ j, j ≤ i → b j ≤ B + ((j:ℝ)-i)*r⁻¹) :
    Falls (fun x => past b t i (B+x)) (fun x => P (r*x)) := by
  induction i generalizing B with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,sub_zero] at start
    intro x y hx xy
    simp only [past]
    rw [ite_eq_left (by linarith),ite_eq_left (by linarith),one_mul,one_mul]
    exact pMono (by exact mul_nonneg hr.le hx)
      (by exact mul_nonneg hr.le (hx.trans xy)) (by gcongr)
  | succ i ih =>
    have hb := line i (by omega)
    push_cast at hb start
    specialize ih (B:=B-r⁻¹) (by linarith) (by
      intro j hj
      have z := line j (by omega)
      push_cast at z
      linarith)
    have z := forwardStep (a:=b i) hr (by linarith)
      (pastEnv b t hr i).nn (pastMono b t i) ih
    rw [sub_add_cancel] at z
    exact z

lemma futureLine (h : EndLaw v η V) {r B : ℝ} (hr : 0 < r) (cap : r ≤ v-η)
    (n i : ℕ) (line : ∀ j, i ≤ j → b j ≤ B + ((j:ℝ)-i)*r⁻¹) :
    Falls (fun x => future b V n i (B+x)) (fun x => Q (r*x)) := by
  induction n generalizing B i with
  | zero =>
    intro x y _ hxy
    have z := h.fast (B+x) _ (sub_nonneg.mpr hxy)
    rw [show B+x+(y-x)=B+y by ring] at z
    have e : V (B+y) ≤ V (B+x)*exp (-(r*y-r*x)) := by
      apply z.trans
      apply mul_le_mul_of_nonneg_left _ (h.nn _)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr hxy)]
    exact (mul_le_mul_of_nonneg_right e (qPos _).le).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (qRatio (by gcongr)) (h.nn _))
  | succ n ih =>
    have hi := line (i+1) (Nat.le_succ _)
    push_cast at hi
    specialize ih (B:=B+r⁻¹) (i+1) (by
      intro j hj
      have z := line j (by omega)
      push_cast
      linarith)
    have u := futureEnv b h n (i+1)
    have z := backwardStep (a:=b (i+1)) hr (by linarith) u.nn (u.tail h.down) ih
    rw [add_sub_cancel_right] at z
    exact z

/-- A tangent can be rotated in both directions, allowing a starting
height and the possible tilt from the endpoint penalty. -/
lemma tangentRates (a : Barrier v η b) (t : ℝ) (i : ℕ)
    (late : 2*max 0 (t-b 0) ≤ i*η) :
    ∃ r : ℝ, 2*η ≤ r ∧ r ≤ v ∧
      t ≤ b i-(i:ℝ)*(r+η)⁻¹ ∧
      (∀ j, j ≤ i → b j ≤ b i + ((j:ℝ)-i)*(r+η)⁻¹) ∧
      (∀ j, i ≤ j → b j ≤ b i + ((j:ℝ)-i)*(r-η)⁻¹) := by
  obtain ⟨r,lo,hi,h⟩ := a.support i
  have e := a.small
  have p : 0 < r := by linarith
  have pm : 0 < r-η := by linarith
  refine ⟨r,lo,hi,?_,?_,?_⟩
  · have hr : r*(r+η) ≤ 2 := by nlinarith [a.cap]
    have diff : η/2 ≤ r⁻¹-(r+η)⁻¹ := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hr e.le]
    have z := h 0
    push_cast at z
    linarith [le_max_right (0:ℝ) (t-b 0),
      mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg (α:=ℝ) i)]
  · intro j hj
    apply (h j).trans
    apply add_le_add le_rfl
    exact mul_le_mul_of_nonpos_left (by simpa only [one_div] using one_div_le_one_div_of_le p (le_add_of_nonneg_right e.le)) (sub_nonpos.mpr (by exact_mod_cast hj))
  intro j hj
  apply (h j).trans
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using one_div_le_one_div_of_le pm (sub_le_self r e.le)) (sub_nonneg.mpr (by exact_mod_cast hj))

end
end Tangent
#print axioms Tangent.pastLine
#print axioms Tangent.futureLine
#print axioms Tangent.tangentRates
