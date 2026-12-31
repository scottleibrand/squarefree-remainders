import StefComparison
import StefUniform
namespace StefPrime.Compare
open Real Filter Topology Finset MeasureTheory StefGeom
noncomputable section

def band (x y : ℝ) := {z : ℝ | |z| ∈ Set.Ioc x y}

lemma band_meas (x y : ℝ) : MeasurableSet (band x y) :=
  (continuous_abs : Continuous (fun x : ℝ => |x|)).measurable measurableSet_Ioc

lemma band_vol {x y : ℝ} (hx : 1 ≤ x) (hy : x < y) :
    volume.real (band x y) = 2*(y-x) := by
  have e : band x y = Set.Ioc x y ∪ Set.Ico (-y) (-x) := by
    ext z
    simp only [band,Set.mem_ofPred_eq,Set.mem_Ioc,Set.mem_union,Set.mem_Ico]
    rcases le_total 0 z with h|h
    · rw [abs_of_nonneg h];constructor
      · exact Or.inl
      rintro (k|k)
      · exact k
      linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro k;right;constructor <;> linarith
      rintro (k|k) <;> constructor <;> linarith
  have dj : Disjoint (Set.Ioc x y) (Set.Ico (-y) (-x)) := by
    exact Set.disjoint_left.mpr fun z a b => by linarith [a.1,b.2]
  rw [e,measureReal_union dj measurableSet_Ico (by simp [volume_Ioc]) (by simp [volume_Ico]),volume_real_Ioc,volume_real_Ico,
    max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

lemma band_pay {x y t : ℝ} (hx : 1 ≤ x) (hy : x < y) (he : y ≤ exp t) (g : ℝ) :
    (∫ z, (band x y).indicator (fun _ => g) z ∂law (exp t)) = (y-x)*exp (-t)*g := by
  have sub : band x y ⊆ Set.Icc (-exp t) (exp t) :=
    fun _ h => abs_le.mp (h.2.trans he)
  rw [avg (exp_pos _),integral_indicator (band_meas _ _),setIntegral_const,
    measureReal_restrict_apply (band_meas _ _),Set.inter_eq_self_of_subset_left sub,
    band_vol hx hy,smul_eq_mul,exp_neg]
  ring

lemma charge {L : ℝ} {R : Finset ℕ} {a b : Grid} (c : Cells L R a b)
    (t : ℝ) (g : Grid) (J : ℝ → ℝ) (ji : Integrable J (law (exp t))) (jn : ∀ z, 0 ≤ J z)
    (lo : ∀ i ∈ R, b i ≤ exp t → ∀ z, |z| ∈ Set.Ioc (a i) (b i) → g i ≤ J z) :
    (∑ i ∈ R, speed a b t i * g i) ≤ ∫ z, J z ∂law (exp t) := by
  have : IsProbabilityMeasure (law (exp t)) := prob (exp_pos _)
  let B := fun i => (band (a i) (b i)).indicator (fun _ => g i)
  let U := R.filter fun i => b i ≤ exp t
  have integ : ∀ i ∈ U, Integrable (B i) (law (exp t)) :=
    fun i _ => (integrable_const _).indicator (band_meas _ _)
  have eq : (∑ i ∈ R, speed a b t i * g i) =
      ∑ i ∈ U, ∫ z, B i z ∂law (exp t) := by
    unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    obtain ⟨h,k,_⟩ := c.1 i hi
    have q : exp (-t) ≤ (b i)⁻¹ ↔ b i ≤ exp t := by
      rw [exp_neg,inv_le_inv₀ (exp_pos _) (by linarith)]
    simp only [speed,q]
    split_ifs with he
    · exact (band_pay h k he _).symm
    · exact zero_mul _
  rw [eq,← integral_finsetSum U integ]
  apply integral_mono (integrable_finsetSum U integ) ji
  intro z
  change (∑ i ∈ U, B i z) ≤ J z
  by_cases m : ∃ i ∈ U, z ∈ band (a i) (b i)
  · obtain ⟨i,hi,bi⟩ := m
    rw [sum_eq_single_of_mem i hi]
    · rw [show B i z = g i from Set.indicator_of_mem bi _]
      exact lo i (mem_filter.mp hi).1 (mem_filter.mp hi).2 _ bi
    intro j hj ne
    apply Set.indicator_of_notMem
    intro bj
    have u := (mem_filter.mp hi).1
    have v := (mem_filter.mp hj).1
    rcases lt_or_gt_of_ne ne with e|e
    · linarith only [c.2 j v i u e,bj.2,bi.1]
    linarith only [c.2 i u j v e,bi.2,bj.1]
  · rw [sum_eq_zero (fun i hi => show B i z = 0 from
        Set.indicator_of_notMem (fun e => m ⟨i,hi,e⟩) _)]
    exact jn z

/-- Only a local uniform integral is needed. J is the surviving
post-jump value including all normalizing factors. -/
structure LocalTest (L w : ℝ) (V : Value) : Prop where
  nn : ∀ s ∈ Set.Icc 0 (log L), ∀ S f, 0 ≤ V s S f
  cont : ∀ S f, Apart w S f → ContinuousOn (fun t => V t S f) (Set.Icc 0 (log L))
  finish : ∀ S f, Apart w S f → exp 1 ≤ V (log L) S f
  drift : ∀ S f, Apart w S f → ∀ t ∈ Set.Ico 0 (log L), ∃ J : ℝ → ℝ,
    Integrable J (law (exp t)) ∧ (∀ z, 0 ≤ J z) ∧
    (∀ i ∉ S, ∀ z, 1 ≤ |z| → |z| ≤ exp t →
      V t (insert i S) (Function.update f i |z|) ≤ J z) ∧
    ∀ r : ℝ, -(∫ z, J z ∂law (exp t)) < r →
      ∃ᶠ z in 𝓝[>] t, slope (fun k => V k S f) t z < r

theorem certificate {L w : ℝ} {V : Value} (h : LocalTest L w V) : Certificate L w V := by
  refine ⟨h.nn,h.cont,h.finish,?_⟩
  intro S f live t ht R a b c dj g _ lo r hr
  obtain ⟨J,ji,jn,next,dr⟩ := h.drift S f live t ht
  apply dr r
  apply lt_of_le_of_lt _ hr
  apply neg_le_neg
  refine charge c _ _ _ ji jn ?_
  intro i hi e z hz
  exact (lo i hi e _ hz).trans
    (next i (fun u => disjoint_left.mp dj u hi) z ((c.1 i hi).1.trans hz.1.le) (hz.2.trans e))

def IntegralBound : Prop := ∀ w : ℝ, 0 < w → ∃ C : ℝ, 0 < C ∧
  ∀ᶠ L : ℝ in atTop, ∃ V : Value, LocalTest L w V ∧
    V 0 ∅ (fun _ => 0) ≤ C * (L^(1-StefCount.beta)/(log L)^((3:ℝ)/2))

theorem boxes_of_integral (m : IntegralBound) : BoxBound := by
  apply boxes_of_local
  intro w hw
  obtain ⟨C,hc,q⟩ := m w hw
  refine ⟨C,hc,?_⟩
  filter_upwards [q] with L h
  obtain ⟨V,t,v⟩ := h
  exact ⟨V,certificate t,v⟩

end
end StefPrime.Compare
#print axioms StefPrime.Compare.charge
#print axioms StefPrime.Compare.boxes_of_integral
