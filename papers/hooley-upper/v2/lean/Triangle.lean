import Select

/-! Exchange two exposed marks. This is the only swap needed. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Peaks

def under (s : ℝ) (K : ℝ → ℝ → ℝ) (p q : ℝ) : ℝ :=
  if 0 < p ∧ 0 < q ∧ p+q<s then K p q else 0

variable {s : ℝ} {K : ℝ → ℝ → ℝ}

lemma under_row (K : ℝ → ℝ → ℝ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) s) :
    (∫ q in Ioo (0:ℝ) s, under s K p q) = ∫ q in Ioo (0:ℝ) (s-p), K p q := by
  have e : under s K p = (Ioo 0 (s-p)).indicator (K p) := by
    funext q
    simp only [under,indicator,mem_Ioo,hp.1,true_and]
    split_ifs <;> first | rfl | grind
  rw [e,integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (Ioo_subset_Ioo_right (sub_le_self _ hp.1.le))]

lemma under_int (hm : Measurable (Function.uncurry K)) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ p q, 0 < p → 0 < q → p+q<s → ‖K p q‖ ≤ B) :
    Integrable (Function.uncurry (under s K))
      ((volume.restrict (Ioo (0:ℝ) s)).prod (volume.restrict (Ioo (0:ℝ) s))) := by
  have m : Measurable (Function.uncurry (under s K)) := by
    apply Measurable.ite _ hm measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  apply Integrable.of_bound m.aestronglyMeasurable B
  filter_upwards with z
  simp only [Function.uncurry,under]
  split
  next a => exact bound _ _ a.1 a.2.1 a.2.2
  next => simpa using hb

theorem swap_tri (hm : Measurable (Function.uncurry K)) {B : ℝ} (hb : 0 ≤ B)
    (bound : ∀ p q, 0 < p → 0 < q → p+q<s → ‖K p q‖ ≤ B) :
    (∫ p in Ioo (0:ℝ) s, ∫ q in Ioo (0:ℝ) (s-p), K p q) =
    (∫ q in Ioo (0:ℝ) s, ∫ p in Ioo (0:ℝ) (s-q), K p q) ∧
    IntegrableOn (fun q => ∫ p in Ioo (0:ℝ) (s-q), K p q) (Ioo (0:ℝ) s) := by
  have hi := under_int hm hb bound
  have e (q : ℝ) (hq : q ∈ Ioo (0:ℝ) s) :
      (∫ p in Ioo (0:ℝ) s, under s K p q) = ∫ p in Ioo (0:ℝ) (s-q), K p q := by
    rw [← under_row (fun a b => K b a) hq]
    apply integral_congr_ae
    filter_upwards with p
    simp only [under,add_comm p q,and_left_comm]
  constructor
  · rw [← setIntegral_congr_fun measurableSet_Ioo (fun _ hp => under_row K hp),
      integral_integral_swap hi,setIntegral_congr_fun measurableSet_Ioo e]
  exact hi.integral_prod_right.congr ((ae_restrict_mem measurableSet_Ioo).mono e)

variable {F : State → ℝ}

def joint (s : ℝ) (F : State → ℝ) (p q : ℝ) :=
  charge (s-p-q) (fun z => before p F (put q z))

lemma Test.exchange (h : Test F) (hs : 0 < s) :
    (∫ p in Ioo (0:ℝ) s, (s-p) * charge (s-p) (before p F)) =
      (∫ p in Ioo (0:ℝ) s, exposed (s-p) (after p F)) ∧
    IntegrableOn (fun p => exposed (s-p) (after p F)) (Ioo (0:ℝ) s) := by
  have jm : Measurable (Function.uncurry (joint s F)) := by
    refine charge_m (F:=fun t : ℝ × ℝ => fun z => before t.1 F (put t.2 z))
      ((measurable_const.sub measurable_fst).sub measurable_snd) ?_
    exact before_m (measurable_fst.comp measurable_fst) h.meas
      (put_m (measurable_snd.comp measurable_fst) measurable_snd)
  have bound (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (b : p+q<s) :
      ‖joint s F p q‖ ≤ s^3 := by
    apply le_trans (charge_bound (s:=s-p-q) (by linarith)
      (F:=fun z => before p F (put q z)) (fun z _ => (h.beforeT p).small _))
    rw [mul_one]
    gcongr <;> linarith
  obtain ⟨sw,si⟩ := swap_tri jm (pow_nonneg hs.le 3) bound
  have l (p : ℝ) (hp : p ∈ Ioo (0:ℝ) s) : (s-p)*charge (s-p) (before p F) =
      4*(∫ q in Ioo (0:ℝ) (s-p), joint s F p q) := by
    have hr := sub_pos.mpr hp.2
    rw [first_peel hr (h.beforeT p).meas
      (test_int hr (h.beforeT p).meas (fun z _ => (h.beforeT p).small z)),
      ← mul_assoc,mul_div_cancel₀ _ hr.ne']
    rfl
  have r (q : ℝ) (_hq : q ∈ Ioo (0:ℝ) s) :
      4*(∫ p in Ioo (0:ℝ) (s-q), joint s F p q) = exposed (s-q) (after q F) := by
    unfold exposed
    congr 1
    have ne : ∀ᵐ p ∂(volume : Measure ℝ), p ≠ q := by
      rw [ae_iff]; simp
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ne] with p hp
    rw [joint,show s-p-q=s-q-p by ring]
    congr 1
    funext z
    unfold before after
    rw [put_comm p q]
    simp only [put,max_le_iff]
    rcases lt_or_gt_of_ne hp with a|a
    · simp [a.not_ge]; grind
    · simp [a.le,a]
  constructor
  · rw [setIntegral_congr_fun measurableSet_Ioo l,integral_const_mul,sw,
      ← integral_const_mul,setIntegral_congr_fun measurableSet_Ioo r]
  exact (si.const_mul 4).congr ((ae_restrict_mem measurableSet_Ioo).mono r)

end Peaks
