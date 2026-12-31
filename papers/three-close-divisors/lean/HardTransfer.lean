import HardWall
namespace TripleBend.Exact
open CapHistory Tangent Real MeasureTheory Set
noncomputable section
variable {v η : ℝ}

/-- Compare two moving boundaries by translating an entire path once.
There is a single terminal cost, regardless of the number of inequalities. -/
theorem translate {V : ℝ → ℝ} (h : EndLaw v η V) {d : ℝ} (hd : 0 ≤ d)
    {b c : Wall} {n : ℕ} (bc : ∀ i < n, c i ≤ b i+d)
    {x y : ℝ} (xy : y ≤ x+d) :
    mass b V n x ≤ exp ((v+η)*d) * mass c V n y := by
  induction n generalizing b c x y with
  | zero =>
    rw [mass,mass]
    have a := (h.slow x d hd).trans (h.decrease xy)
    rw [neg_mul,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm (V y)] at a
    exact a
  | succ n ih =>
    have r : max (c 0) y - d ≤ max (b 0) x :=
      sub_le_iff_le_add.mpr (max_le
        ((bc 0 (by omega)).trans (by gcongr; exact le_max_left _ _))
        (xy.trans (by gcongr;exact le_max_right _ _)))
    rw [massStep,massStep,after,after,shiftIoi _ (max (c 0) y) d]
    have p := massEnv' h (slide c 1) n
    have q := massEnv' h (slide b 1) n
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (tailMono (fun t => p.nn (d+t)) (shiftTailInt (p.tail h.down) d) r) (exp_pos _).le)
    rw [← integral_const_mul]
    apply setIntegral_mono_on (q.tail h.down _) ((shiftTailInt (p.tail h.down) d _).const_mul _)
      measurableSet_Ioi
    intro t _
    exact ih (fun i hi => bc (1+i) (by omega)) (add_comm _ _).le

open TripleCount

theorem transfer (h : RootRate v) {T : ℝ} (t : 1 ≤ T) {K : ℕ} (hk : (K:ℝ) ≤ T)
    (M : ℕ) {V : ℝ → ℝ} (law : EndLaw v η V) :
    mass (boundary v K M) V (bendIndex v K) 0 ≤ exp ((v+η)*gap) *
      mass (wall (rates v K) (startHeight T M)) V (bendIndex v K) 0 := by
  apply translate law gapNN _ (le_add_of_nonneg_right gapNN)
  intro i hi
  have a := (lowAt h t hk hi).2
  have r := (compare h M hi).2
  rw [wall,level,startHeight]
  rw [level] at a
  linarith only [a,r]
end
end TripleBend.Exact
#print axioms TripleBend.Exact.translate
#print axioms TripleBend.Exact.transfer
