import Divisors

/-! Direct comparison for every finite cutoff. A divisor at log d contributes
exactly the length w, with the endpoints reversed when integrating in y. -/
open MeasureTheory Filter Topology Finset DeltaLimit
noncomputable section
namespace DeltaOrder

theorem delta_nn (n : ℕ) (w : ℝ) : 0 ≤ delta n w :=
  Real.iSup_nonneg fun _ => Nat.cast_nonneg _

lemma count_le (n : ℕ) (w a : ℝ) :
    (↑(n.divisors.filter fun i : ℕ => Real.log i ∈ Set.Ioc a (a+w)).card : ℝ) ≤ delta n w := by
  apply le_ciSup _ a
  refine ⟨tau n, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem window_cover {x n : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) {w : ℝ} (hw : 0 ≤ w) :
    w * tau n ≤ (Real.log x+w) * delta n w := by
  let I := Set.Ico 0 (Real.log x+w)
  let J (i : ℕ) := Set.Ico (Real.log i) (Real.log i+w)
  let f (i : ℕ) := (J i).indicator (fun _ => (1:ℝ))
  have hvol : volume I ≠ ⊤ := by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hf (i : ℕ) (_ : i ∈ n.divisors) : IntegrableOn (f i) I :=
    (integrableOn_const hvol).indicator measurableSet_Ico
  have h1 (i : ℕ) (hi : i ∈ n.divisors) : (∫ y in I, f i y) = w := by
    have hip := Nat.pos_of_mem_divisors hi
    have hix := (Nat.le_of_dvd hn (Nat.mem_divisors.mp hi).1).trans hx
    have hsub : J i ⊆ I := Set.Ico_subset_Ico
      (Real.log_nonneg (by exact_mod_cast hip))
      (add_le_add_left (Real.log_le_log (by positivity) (by exact_mod_cast hix)) _)
    unfold f
    rw [setIntegral_indicator (show MeasurableSet (J i) from measurableSet_Ico),
      Set.inter_eq_self_of_subset_right hsub, setIntegral_const, Real.volume_real_Ico,
      add_sub_cancel_left,max_eq_left hw,smul_eq_mul,mul_one]
  have h2 (y : ℝ) (_ : y ∈ I) : (∑ i ∈ n.divisors, f i y) ≤ delta n w := by
    refine le_trans (le_of_eq ?_) (count_le n w (y-w))
    rw [← sum_boole]
    refine sum_congr rfl fun i _ => ?_
    simp only [f,J,Set.indicator,Set.mem_Ico,Set.mem_Ioc,sub_add_cancel]
    split_ifs <;> first | rfl | exfalso; grind
  have h := setIntegral_mono_on (integrable_finsetSum n.divisors hf)
    (integrableOn_const hvol) measurableSet_Ico h2
  have hx1 : 1 ≤ (x:ℝ) := by exact_mod_cast hn.trans hx
  have hx0 := Real.log_nonneg hx1
  rw [integral_finsetSum _ hf, sum_congr rfl h1, sum_const, nsmul_eq_mul,
    setIntegral_const, Real.volume_real_Ico, sub_zero, max_eq_left (by positivity),
    smul_eq_mul] at h
  rw [mul_comm]
  exact h

theorem finiteCover (x : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    w^2 * total (fun _ => 1) x ≤ (Real.log x+w)^2 * target (fun _ => 1) x w := by
  unfold total target
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun n hn => ?_
  simp only [weight,one_mul,← mul_pow]
  exact pow_le_pow_left₀ (by unfold tau; positivity)
    (window_cover (mem_Icc.mp hn).1 (mem_Icc.mp hn).2 hw) _

lemma two_le {x : ℕ} (h : 0 < Real.log x) : 2 ≤ x := by
  exact_mod_cast (Real.log_pos_iff (Nat.cast_nonneg _)).mp h

/-- From a lower bound for the squared divisor sum to the same order
for the squared concentration, after division by log² x. -/
theorem finiteLower
    (totalLB : ∃ c : ℝ, 0 < c ∧ ∀ x : ℕ, 0 < Real.log x →
      c * ((x:ℝ)*(Real.log x)^3) ≤ total (fun _ => 1) x)
    {w : ℝ} (hw : 0 < w) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : ℕ, 0 < Real.log x →
      a * ((x:ℝ) * Real.log x) ≤ target (fun _ => 1) x w := by
  obtain ⟨c,hc,hl⟩ := totalLB
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 1 + w / Real.log 2
  have ha : 0 < A := by unfold A; positivity
  refine ⟨w^2*c/A^2, by positivity, fun x hx => ?_⟩
  have hx2 := two_le hx
  have hs : Real.log x + w ≤ A * Real.log x := by
    have h : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
    unfold A
    rw [add_mul,one_mul]
    exact add_le_add le_rfl ((div_mul_cancel₀ w ht.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left h (by positivity)))
  have ht' : 0 ≤ target (fun _ => 1) x w := sum_nonneg fun _ _ => by positivity
  apply (mul_le_mul_iff_left₀ (show 0 < (A * Real.log x)^2 by positivity)).mp
  calc
    _ = w^2 * (c * ((x:ℝ) * (Real.log x)^3)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hl x hx) (sq_nonneg _)
    _ ≤ _ := finiteCover x hw.le
    _ ≤ _ := by
      rw [mul_comm (target _ _ _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) ht'

#print axioms window_cover
#print axioms finiteLower

end DeltaOrder
