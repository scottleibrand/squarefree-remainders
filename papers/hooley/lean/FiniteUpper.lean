import FiniteBand

/-! The direct transfer needs no limit process or probability measure on integers. -/
open DeltaLimit MeasureTheory Finset
noncomputable section
namespace DeltaOrder

def fullMass {d : ℝ} (A : Cut d) (L : ℝ) (n : ℕ) := ∫ u, ‖bandFn A L n u‖

lemma fullMass_nn {d : ℝ} (A : Cut d) (L : ℝ) (n : ℕ) : 0 ≤ fullMass A L n :=
  integral_nonneg fun _ => norm_nonneg _

theorem massBound (pair : RawEstimate) {d : ℝ} (A : Cut d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℕ, 0 < Real.log x →
      (∑ n ∈ Icc 1 x, weight (fun _ => 1) n * (fullMass A (Real.log x) n)^2) ≤
      M * ((x:ℝ) * (Real.log x)^3) := by
  obtain ⟨c,hc,h⟩ := pair A.B A.pos
  have hk : 0 ≤ ∫ p, kernel p ∂plane := integral_nonneg (fun p => by unfold kernel; positivity)
  refine ⟨c * (∫ p, kernel p ∂plane), by positivity, fun x hx => ?_⟩
  have bn := bandPair A (show 0 ≤ c * ((x:ℝ)*(Real.log x)^3) by positivity) le_rfl (h x hx)
  refine (pairIntegral (g := fun n u => ‖bandFn A (Real.log x) n u‖)
    (fun n => (bandInt A hx n).norm) (kernel_int.const_mul _) bn).trans_eq ?_
  rw [integral_const_mul]
  ring

theorem cloudCost {L d w : ℝ} (A : Cut d) (hL : 0 < L)
    (hw : 0 ≤ w) (hd : 0 ≤ d) (hd1 : d < 1) (n : ℕ) :
    (cloud n hL).peak w ≤ factor w d * fullMass A L n := by
  have ht := (cloud n hL).top_bound hw hd hd1 A.noise A.tail
    (fullMass_nn A L n) (le_refl 0) (by
      intro y
      rw [smooth_formula A, add_zero]
      exact invBound _ _)
  rwa [add_zero] at ht

lemma peak_square {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    weight (fun _ => 1) n * ((cloud n hL).peak w)^2 = L^2 * (1 * delta n w ^ 2) := by
  have ht : 0 < tau n := by
    have ht' := card_pos.mpr (show n.divisors.Nonempty from
      ⟨1,Nat.one_mem_divisors.mpr (by omega)⟩)
    unfold tau
    positivity
  rw [weight,exact_peak]
  field_simp

theorem finiteUpper (pair : RawEstimate) {w : ℝ} (hw : 0 < w) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : ℕ, 0 < Real.log x →
      target (fun _ => 1) x w ≤ b * ((x:ℝ) * Real.log x) := by
  obtain ⟨A⟩ := Tent.cut (1/2) (by norm_num)
  obtain ⟨M,hM,hm⟩ := massBound pair A
  let b := (factor w (1/2))^2 * M
  have hb : 0 ≤ b := mul_nonneg (sq_nonneg _) hM
  refine ⟨b+1,by positivity,fun x hx => ?_⟩
  have h : (Real.log x)^2 * target (fun _ => 1) x w ≤
      (factor w (1/2))^2 * (M * ((x:ℝ)*(Real.log x)^3)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm x hx) (sq_nonneg _))
    unfold target
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun n hn => ?_
    rw [← peak_square hx (mem_Icc.mp hn).1,mul_left_comm ((factor w (1/2))^2),← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((cloud n hx).peak_nn w)
      (cloudCost A hx hw.le (by norm_num) (by norm_num) n) 2) (weight_nn n)
  apply (mul_le_mul_iff_right₀ (show 0 < (Real.log x)^2 by positivity)).mp
  refine h.trans ?_
  unfold b
  nlinarith only [show 0 ≤ (x:ℝ)*(Real.log x)^3 by positivity]

#print axioms finiteUpper
end DeltaOrder
