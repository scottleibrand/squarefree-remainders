import Peel

/-! Bounded tests for the size-biased identity at the largest part.
We retain the largest physical mass together with the whole continuous curve. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

variable {s : ℝ} {F : State → ℝ}

def before (p : ℝ) (F : State → ℝ) (z : State) :=
  if z.1 ≤ p then F (put p z) else 0

def after (p : ℝ) (F : State → ℝ) (z : State) :=
  if p < z.1 then F (put p z) else 0

def size (F : State → ℝ) (z : State) := z.1 * F z

def weighted (s : ℝ) (F : State → ℝ) := charge s (size F)
def exposed (s : ℝ) (F : State → ℝ) :=
  4 * ∫ p in Ioo (0:ℝ) s, charge (s-p) (before p F)

@[fun_prop] lemma before_m {X : Type*} [MeasurableSpace X] {p : X → ℝ} {z : X → State}
    (hp : Measurable p) (hf : Measurable F) (hz : Measurable z) :
    Measurable fun x => before (p x) F (z x) :=
  Measurable.ite (measurableSet_le (measurable_fst.comp hz) hp)
    (hf.comp (put_m hp hz)) measurable_const

@[fun_prop] lemma after_m {X : Type*} [MeasurableSpace X] {p : X → ℝ} {z : X → State}
    (hp : Measurable p) (hf : Measurable F) (hz : Measurable z) :
    Measurable fun x => after (p x) F (z x) :=
  Measurable.ite (measurableSet_lt hp (measurable_fst.comp hz))
    (hf.comp (put_m hp hz)) measurable_const

lemma size_m (hf : Measurable F) : Measurable (size F) :=
  measurable_fst.mul hf

lemma range_put {p : ℝ} (hp : p ∈ Ioo (0:ℝ) s) {z : State}
    (hz : z.1 ∈ Icc (0:ℝ) (s-p)) : (put p z).1 ∈ Icc (0:ℝ) s :=
  ⟨le_max_of_le_left hp.1.le,max_le hp.2.le (hz.2.trans (sub_le_self _ hp.1.le))⟩

structure Test (F : State → ℝ) : Prop where
  meas : Measurable F
  small : ∀ z, ‖F z‖ ≤ 1

lemma Test.beforeT (h : Test F) (p : ℝ) : Test (before p F) := by
  refine ⟨before_m measurable_const h.meas measurable_id,fun z => ?_⟩
  unfold before; split
  · exact h.small _
  · simp

lemma Test.afterT (h : Test F) (p : ℝ) : Test (after p F) := by
  refine ⟨after_m measurable_const h.meas measurable_id,fun z => ?_⟩
  unfold after; split
  · exact h.small _
  · simp

lemma test_int (hs : 0 < s) (hf : Measurable F) {B : ℝ}
    (hb : ∀ z : State, z.1 ∈ Icc (0:ℝ) s → ‖F z‖ ≤ B) :
    Integrable (fun ω => F (state s ω)) sticks :=
  Integrable.of_bound (hf.comp (state_m' s)).aestronglyMeasurable B
    (Eventually.of_forall fun ω => hb _ (state_range hs ω))

lemma charge_bound (hs : 0 < s) {B : ℝ}
    (hb : ∀ z : State, z.1 ∈ Icc (0:ℝ) s → ‖F z‖ ≤ B) :
    ‖charge s F‖ ≤ s^3*B := by
  rw [charge,norm_mul,Real.norm_of_nonneg (pow_nonneg hs.le _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
  simpa using (norm_integral_le_of_norm_le_const (μ:=sticks)
    (f:=fun ω => F (state s ω))
    (Eventually.of_forall fun ω => hb _ (state_range hs ω)))

lemma row_int {G : ℝ → State → ℝ} (hG : Measurable (Function.uncurry G)) {B : ℝ}
    (hB : ∀ p ∈ Ioo (0:ℝ) s, ∀ z : State, z.1 ∈ Icc (0:ℝ) (s-p) → ‖G p z‖ ≤ B) :
    IntegrableOn (fun p => charge (s-p) (G p)) (Ioo (0:ℝ) s) := by
  have h : IntegrableOn (fun p : ℝ => (s-p)^3*B) (Ioo (0:ℝ) s) :=
    (by fun_prop : Continuous (fun p : ℝ => (s-p)^3*B)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  exact h.mono' (charge_m (measurable_const.sub measurable_id) hG).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun p hp =>
      charge_bound (sub_pos.mpr hp.2) (hB p hp))

lemma Test.size_bound (h : Test F) (z : State) (hz : z.1 ∈ Icc (0:ℝ) s) :
    ‖size F z‖ ≤ s := by
  rw [size,norm_mul,Real.norm_of_nonneg hz.1]
  exact (mul_le_of_le_one_right hz.1 (h.small z)).trans hz.2

lemma Test.before_int (h : Test F) (s : ℝ) :
    IntegrableOn (fun p => charge (s-p) (before p F)) (Ioo (0:ℝ) s) :=
  row_int (G:=fun p => before p F) (before_m measurable_fst h.meas measurable_snd)
    (fun p _ z _ => (h.beforeT p).small z)

lemma Test.split (h : Test F) (p : ℝ) (hp : p ∈ Ioo (0:ℝ) s) :
    charge (s-p) (fun z => size F (put p z)) -
    s * charge (s-p) (before p F) =
    weighted (s-p) (after p F) - (s-p) * charge (s-p) (before p F) := by
  have hr := sub_pos.mpr hp.2
  have i := test_int (F:=fun z => size F (put p z)) hr ((size_m h.meas).comp (put_m (measurable_const (a:=p)) measurable_id))
    (B:=s) (fun z hz => h.size_bound _ (range_put hp hz))
  have j := test_int hr (h.beforeT p).meas (fun z _ => (h.beforeT p).small z)
  have k := test_int hr (size_m (h.afterT p).meas) (h.afterT p).size_bound
  unfold weighted charge
  rw [mul_left_comm s,←mul_sub,show (s-p)*((s-p)^3*_) = _ from mul_left_comm _ _ _,
    ←mul_sub,←integral_const_mul,←integral_const_mul,←integral_sub i (j.const_mul _),
    ←integral_sub k (j.const_mul _)]
  congr 1
  apply integral_congr_ae
  filter_upwards with ω
  simp only [size,put,before,after]
  rcases le_or_gt (state (s-p) ω).1 p with a|a
  · rw [ite_eq_left a,ite_eq_right (not_lt.mpr a),max_eq_left a]; ring
  · rw [ite_eq_right (not_le.mpr a),ite_eq_left a,max_eq_right a.le]; ring

end Peaks
