import Accounting

/-! Integrating the policy with a positive lower cutoff. The two regions
below and above the first cutoff are disjoint. Omitting smaller first
pieces is safe because the pointwise excess is nonnegative. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

theorem integrated_largest {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    {F : State → ℝ} (hf : Safe F)
    (hn : ∀ z b, Box z.2 b → 0 ≤ F z) :
    (∫ p in Ioo a s, leading s F p) ≤ charge s F ∧
    IntegrableOn (leading s F) (Ioo a s) := by
  have eq : Ioi a ∩ Ioo (0:ℝ) s = Ioo a s := by
    ext p
    simp only [mem_inter_iff,mem_Ioi,mem_Ioo]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,ha.trans h.1,h.2⟩⟩
  obtain ⟨v,i⟩ := largest hs hf measurableSet_Ioi ha (fun _ hp => le_of_lt hp)
  rw [eq] at v i
  rw [← v]
  refine ⟨?_,i⟩
  unfold charge
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  apply integral_mono_ae ((hf.restrict measurableSet_Ioi).integrable hs) (hf.integrable hs)
  filter_upwards [state_box hs] with ω hw
  unfold restrictMax
  by_cases h : (state s ω).1 ∈ Ioi a
  · rw [indicator_of_mem h]
  rw [indicator_of_notMem h]
  exact hn _ _ hw.1

def switchSet (p : ℝ) : Set ℝ :=
  {q | (1-p)/2 < q ∧ q < p ∧ 12*(1-2*p) ≥ 4.195*(1-p-q)}

lemma switch_meas (p : ℝ) : MeasurableSet (switchSet p) := by
  refine (measurableSet_lt measurable_const measurable_id).inter
    ((measurableSet_lt measurable_id measurable_const).inter ?_)
  exact measurableSet_le (f:=fun q : ℝ => 4.195*(1-p-q)) (g:=fun _ => 12*(1-2*p))
    (by fun_prop) measurable_const

def pairDomain (p : ℝ) := (Ioi p ∪ switchSet p) ∩ Ioo 0 (1-p)
def credit (p : ℝ) :=
  ((1-p)*moment - 12*max 0 (1-2*p) +
    (∫ q in pairDomain p, compensation p q) +
    4*charge (1-p) (recover p (switchSet p))) / p

lemma credit_le {p : ℝ} (hp : p ∈ Ioo (3/8:ℝ) 1) :
    credit p ≤ leading 1 gain p := by
  have h : p ∈ Ioo (1/3:ℝ) 1 := ⟨by linarith [hp.1],hp.2⟩
  rw [credit,div_le_iff₀ (by linarith [hp.1] : 0 < p),mul_comm (leading 1 gain p)]
  exact switched h (switch_meas p) (fun _ u => u.2.1.le) (fun _ u => u.1)

theorem first_budget {A B : ℝ → ℝ}
    (i : IntegrableOn A (Ioo (1/5:ℝ) (3/8)))
    (j : IntegrableOn B (Ioo (3/8:ℝ) 1))
    (a : ∀ p ∈ Ioo (1/5:ℝ) (3/8), A p ≤ leading 1 gain p)
    (b : ∀ p ∈ Ioo (3/8:ℝ) 1, B p ≤ credit p) :
    3 + (∫ p in Ioo (1/5:ℝ) (3/8), A p) + (∫ p in Ioo (3/8:ℝ) 1, B p) ≤ moment := by
  obtain ⟨h,k⟩ := integrated_largest (by norm_num : (0:ℝ) < 1/5) zero_lt_one gain_safe
    (fun z _ w => (gain_bounds z w).1)
  rw [initial_gain] at h
  have ka := k.mono_set (Ioo_subset_Ioo_right (by norm_num : (3/8:ℝ) ≤ 1))
  have kb := k.mono_set (Ioo_subset_Ioo_left (by norm_num : (1/5:ℝ) ≤ 3/8))
  have u := integral_mono_ae i ka ((ae_restrict_mem measurableSet_Ioo).mono a)
  have v := integral_mono_ae j kb ((ae_restrict_mem measurableSet_Ioo).mono
    (fun p hp => (b p hp).trans (credit_le hp)))
  have e : (∫ p in Ioo (1/5:ℝ) (3/8), leading 1 gain p) +
      (∫ p in Ioo (3/8:ℝ) 1, leading 1 gain p) =
      (∫ p in Ioo (1/5:ℝ) 1, leading 1 gain p) := by
    rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (1/5:ℝ) ≤ 3/8),
      ← intervalIntegral.integral_of_le (by norm_num : (3/8:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (1/5:ℝ) ≤ 1)]
    apply intervalIntegral.integral_add_adjacent_intervals
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr ka
    · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr kb
  linarith only [e,h,u,v]

#print axioms first_budget
end Peaks
