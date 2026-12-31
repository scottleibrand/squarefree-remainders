import CapAssign
namespace CapHistory
open MeasureTheory Real Set PDF PowerGate AiryClock
noncomputable section

variable (a b : ℕ → ℝ)
def intensity (i : ℕ) (u : ℝ) := PowerBoxes.mark (b i) u - PowerBoxes.mark (a i) u

lemma intensityC (i : ℕ) : Continuous (intensity a b i) := by
  unfold intensity PowerBoxes.mark PowerBoxes.CDF
  fun_prop

lemma firstLabel (u T : ℝ) (S : Finset ℕ)
    (h : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ b i) :
    (∫ y, (∑ i ∈ S, inLabel (a i) (b i) y *
      (if u ≤ T then exp (u-T) * ∏ j ∈ S.erase i, remaining (intensity a b) T j u else 0))
      ∂(marks u).law) =
    if u ≤ T then exp (u-T) * firstDensity (intensity a b) T S u else 0 := by
  by_cases ht : u ≤ T
  · simp only [ht,ite_true]
    rw [integral_finsetSum,firstDensity,Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [integral_mul_const,labelMass u (h i hi).1 (h i hi).2]
      unfold intensity
      ring
    exact fun i _ => ((inPay (a i) (b i)).int _).mul_const _
  simp [ht]

theorem assignMass (T : ℝ) (n j : ℕ) (S : Finset ℕ) (p : Trace)
    (hS : S.card = n) (h : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ b i) :
    paths unscored.plan n j p (branch a b T n S) =
      if p.1 0 ≤ T then exp (p.1 0-T) * ∏ i ∈ S, remaining (intensity a b) T i (p.1 0) else 0 := by
  induction n generalizing S p j with
  | zero =>
    have z := Finset.card_eq_zero.mp hS
    simp [paths,branch,terminal,assign,z]
  | succ n ih =>
    have ne : S.Nonempty := Finset.card_pos.mp (by omega)
    rw [← firstArrival (intensityC a b) T _ S ne,← strip,paths]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro s
    dsimp only
    rw [scoreOne,one_mul,← firstLabel a b _ _ S h]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp only
    rw [assignStep]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih _ _ _ (by rw [Finset.card_erase_of_mem hi,hS,Nat.add_sub_cancel])
      (fun k hk => h k (Finset.mem_of_mem_erase hk))]
    rfl

/-- The full atom, including absence of any other arrivals. No
Poisson splitting theorem or conditional independence input. -/
theorem atom {t L : ℝ} (ht : 0 < t) (hl : t ≤ L) (S : Finset ℕ) (p : Trace)
    (start : p.1 0 = log t) (h : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ b i) :
    plain S.card p (branch a b (log L) S.card S) =
      exp (-(log L-log t)) * ∏ i ∈ S, (PowerBoxes.mass t L (b i) - PowerBoxes.mass t L (a i)) := by
  rw [plain,assignMass a b _ _ _ _ _ rfl h,start,ite_eq_left (log_le_log ht hl),neg_sub]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [remaining]
  exact intervalIntegral.integral_sub (PowerBoxes.markInt ..) (PowerBoxes.markInt ..)

end
end CapHistory
#print axioms CapHistory.atom
