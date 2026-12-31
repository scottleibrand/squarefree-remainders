import TripleCapSum
import TripleMarks
namespace TripleEntropy
open MeasureTheory Finset Real

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
lemma unionN {n : ℕ} (E : Fin n → Set Ω) {b : ℝ}
    (h : ∀ i, μ.real (E i) ≤ b) : μ.real (⋃ i, E i) ≤ n * b := by
  simpa using (measureReal_biUnion_finset_le (μ:=μ) univ E).trans
    (sum_le_sum (s:=univ) fun i _ => h i)

lemma extendCount {j l : ℕ} (h : j ≤ l) :
    (2:ℝ)^j * 3^(l-j) = exp (-(log (3/2))*j) * 3^l := by
  rw [mul_comm (-log _),exp_nat_mul,exp_neg,exp_log (by norm_num),
    ← Nat.add_sub_of_le h, pow_add]
  rw [Nat.add_sub_cancel_left,← mul_assoc,← mul_pow]
  norm_num

/-- The bound on each joint event uses two slots. No independence of
different extension attempts or different pair words is required. -/
theorem cappedUnion (i k : ℕ) (L : Finset ℕ) (hl : ∀ l ∈ L, i ≤ l)
    (b : ℝ) (hb : 0 ≤ b) (q : ℕ → ℝ)
    (tail : ∑ l ∈ L, 3^l * q l ≤ exp (log (3/2)*k))
    (P : (j : ℕ) → Fin (i.choose j * 2^j) → Set Ω)
    (E : (j : ℕ) → Fin (i.choose j * 2^j) → (l : ℕ) → Fin (2^j * 3^(l-j)) → Set Ω)
    (pair : ∀ j ≤ i, ∀ a, μ.real (P j a) ≤ b)
    (joint : ∀ j ≤ i, ∀ a, ∀ l ∈ L, ∀ d, μ.real (P j a ∩ E j a l d) ≤ b * q l) :
    μ.real (⋃ j ∈ range (i+1), ⋃ a, P j a ∩ (⋃ l ∈ L, ⋃ d, E j a l d)) ≤
      b * capped i k := by
  rw [capped,mul_sum]
  refine (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun j hj => ?_)
  have ji := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [term,mul_left_comm,words]
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=2),← Nat.cast_pow,← Nat.cast_mul]
  apply unionN
  intro a
  rw [mul_min_of_nonneg _ _ hb,mul_one]
  refine le_min ((measureReal_mono Set.inter_subset_left).trans (pair j ji a)) ?_
  simp only [Set.inter_iUnion]
  rw [mul_sub,exp_sub,div_eq_inv_mul,← exp_neg,← neg_mul,← mul_assoc]
  refine (measureReal_biUnion_finset_le _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left tail (by positivity : 0 ≤ b * exp _)))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl'
  refine (unionN μ _ (joint j ji a l hl')).trans_eq ?_
  push_cast
  rw [extendCount (ji.trans (hl l hl'))]
  ring
end TripleEntropy
#print axioms TripleEntropy.cappedUnion

namespace TripleEntropy
open MeasureTheory Set Real
open scoped ENNReal

/-- Area estimate after fixing all coordinates except the final two differences.
The second window may move with the first mark. -/
theorem movingWindow {w a : ℝ} (f : ℝ → ℝ) {E : Set (ℝ × ℝ)}
    (me : MeasurableSet E)
    (sub : ∀ x y, (x,y) ∈ E → |x-a| < w ∧ |y-f x| < w) :
    ((volume : Measure ℝ).prod volume) E ≤ ENNReal.ofReal (2*w)^2 := by
  let S := Ioo (a-w) (a+w)
  rw [Measure.prod_apply me]
  calc
    _ ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (2*w)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        refine (measure_mono (t:=Ioo (f x-w) (f x+w)) ?_).trans_eq ?_
        · intro y hy
          obtain ⟨h,g⟩ := abs_lt.mp (sub x y hy).2
          exact ⟨by linarith,by linarith⟩
        rw [Real.volume_Ioo,show f x+w-(f x-w) = 2*w by ring]
      rw [indicator_of_notMem hx]
      have e : Prod.mk x ⁻¹' E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        obtain ⟨h,g⟩ := abs_lt.mp (sub x y hy).1
        exact hx ⟨by linarith,by linarith⟩
      simp [e]
    _ = _ := by
      unfold S
      rw [lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo,
        show a+w-(a-w) = 2*w by ring,pow_two]
end TripleEntropy
#print axioms TripleEntropy.movingWindow
