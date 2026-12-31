import TripleWindow
namespace TripleCount
open MeasureTheory Finset Real
open scoped ENNReal
noncomputable section

theorem bandUpper {k : ℕ} (hk : 0 < k) {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (∫ x in shell (k+1) (Set.Icc (t-1) t), iidWeight v x) ≤ v/√(k:ℝ) := by
  let E := Set.Icc (t-1) t ∩ Set.Ici (0:ℝ)
  have e : shell (k+1) (Set.Icc (t-1) t) = shell (k+1) E := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2,sum_nonneg fun i _ => h.1 i⟩,fun h => ⟨h.1,h.2.1⟩⟩
  have he : MeasurableSet E := measurableSet_Icc.inter measurableSet_Ici
  have a : IntegrableOn (fun _ : ℝ => v/√(k:ℝ)) (Set.Icc (t-1) t) :=
    continuous_const.integrableOn_Icc
  have b : ∫ _ in Set.Icc (t-1) t, v/√(k:ℝ) = v/√(k:ℝ) := by
    rw [setIntegral_const,Real.volume_real_Icc];simp
  rw [e,gapIntegral k v he (fun _ h => h.2)]
  refine le_trans ?_ ((setIntegral_mono_set (s:=E) a (ae_of_all _ fun _ => by positivity)
    (ae_of_all _ fun _ h => Set.inter_subset_left h)).trans_eq b)
  refine integral_mono_of_nonneg ?_ (a.mono_set Set.inter_subset_left) ?_
  · filter_upwards [ae_restrict_mem he] with x hx
    have hx' : 0 ≤ x := hx.2
    change 0 ≤ erlang v k x
    unfold erlang StefWalk.mass;positivity
  filter_upwards [ae_restrict_mem he] with x hx
  rw [le_div_iff₀ (by positivity : 0 < √(k:ℝ)),erlang,mul_assoc]
  exact mul_le_of_le_one_right hv.le (gammaUpper hk (mul_nonneg hv.le hx.2))

variable {r k : ℕ} {v t : ℝ} {A : Set (Times r)}

def simultaneous (A : Set (Times r)) (k : ℕ) (t : ℝ) : Set (Times r × Times (k+1)) :=
  {z | z.1 ∈ A ∧ z.2 ∈ shell (k+1) (Set.Icc (t-totalGap z.1-1) (t-totalGap z.1))}

def together (A : Set (Times r)) (k : ℕ) (v t : ℝ) :=
  ∫ z in simultaneous A k t, iidWeight v z.1 * iidWeight v z.2

lemma simMeas (ha : MeasurableSet A) :
    MeasurableSet (simultaneous A k t) := by
  change MeasurableSet {z : Times r × Times (k+1) | z.1 ∈ A ∧
    (∀ i, 0 ≤ z.2 i) ∧ t - (∑ i, z.1 i) - 1 ≤ (∑ i, z.2 i) ∧ (∑ i, z.2 i) ≤ t - ∑ i, z.1 i}
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine (ha.preimage measurable_fst).inter ((MeasurableSet.iInter fun i => ?_).inter
    (MeasurableSet.inter ?_ ?_))
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_le (by fun_prop) (by fun_prop)

lemma densityCont (v : ℝ) (m : ℕ) : Continuous (iidWeight (n:=m) v) := by
  unfold iidWeight
  fun_prop

lemma togetherEq (ha : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i) :
    (together A k v t = ∫ x in A, iidWeight v x *
      ∫ y in shell (k+1) (Set.Icc (t-totalGap x-1) (t-totalGap x)), iidWeight v y) ∧
    IntegrableOn (fun x => iidWeight v x *
      ∫ y in shell (k+1) (Set.Icc (t-totalGap x-1) (t-totalGap x)), iidWeight v y) A := by
  let f := fun z : Times r × Times (k+1) => iidWeight v z.1 * iidWeight v z.2
  let B := simultaneous A k t
  have hb : MeasurableSet B := simMeas ha
  have sub : B ⊆ Set.Icc 0 ((fun _ => t),(fun _ => t)) := by
    intro z hz
    obtain ⟨a,b,_,e⟩ := hz
    have p := pos z.1 a
    have q : (∑ i, z.1 i) + (∑ i, z.2 i) ≤ t := by unfold totalGap at e;linarith
    refine ⟨⟨p,b⟩,⟨fun i => ?_,fun i => ?_⟩⟩
    · exact (single_le_sum (f:=z.1) (fun i _ => p i) (mem_univ i)).trans
        ((le_add_of_nonneg_right (sum_nonneg (fun i _ => b i))).trans q)
    · exact (single_le_sum (f:=z.2) (fun i _ => b i) (mem_univ i)).trans
        ((le_add_of_nonneg_left (sum_nonneg (fun i _ => p i))).trans q)
  have cf : Continuous f := ((densityCont v r).comp continuous_fst).mul
    ((densityCont v (k+1)).comp continuous_snd)
  have int : IntegrableOn f B :=
    (cf.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set sub
  have valid : Integrable (B.indicator f) ((MeasureTheory.volume : Measure (Times r)).prod
      (MeasureTheory.volume : Measure (Times (k+1)))) := (integrable_indicator_iff hb).mpr int
  let g (x : Times r) := iidWeight v x *
    ∫ y in shell (k+1) (Set.Icc (t-totalGap x-1) (t-totalGap x)), iidWeight v y
  have eq : (fun x => ∫ y, B.indicator f (x,y)) = A.indicator g := by
    funext x
    by_cases h : x ∈ A
    · rw [Set.indicator_of_mem h]
      let C := shell (k+1) (Set.Icc (t-totalGap x-1) (t-totalGap x))
      have mc : MeasurableSet C := by
        have a := hb.preimage (measurable_const (a:=x) |>.prodMk measurable_id)
        simpa [B,simultaneous,Set.preimage,h,C] using a
      unfold g
      rw [←integral_const_mul,←integral_indicator mc]
      apply integral_congr_ae
      refine ae_of_all _ fun y => ?_
      change B.indicator f (x,y) = C.indicator (fun a => iidWeight v x * iidWeight v a) y
      by_cases hy : y ∈ C
      · rw [Set.indicator_of_mem (show (x,y) ∈ B from ⟨h,hy⟩),Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (show (x,y) ∉ B from fun m => hy m.2),Set.indicator_of_notMem hy]
    · simp [B,simultaneous,h,Set.indicator]
  refine ⟨?_,?_⟩
  · change (∫ z in B, f z) = ∫ x in A, g x
    rw [←integral_indicator hb,←integral_indicator ha]
    refine (integral_prod _ valid).trans ?_
    rw [eq]
  · change IntegrableOn g A
    rw [← integrable_indicator_iff ha,←eq]
    exact valid.integral_prod_left
end
end TripleCount
#print axioms TripleCount.bandUpper
#print axioms TripleCount.togetherEq

namespace TripleCount
open MeasureTheory Real Finset

theorem bridgeUpper {r k : ℕ} {v : ℝ} {A : Set (Times r)}
    (ha : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i)
    (int : IntegrableOn (iidWeight v) A) (hk : 0 < k) (hv : 0 < v) (t : ℝ) :
    together A k v t ≤ (∫ x in A, iidWeight v x) * (v/√(k:ℝ)) := by
  rw [(togetherEq (k:=k) (v:=v) (t:=t) ha pos).1,←integral_mul_const]
  refine integral_mono_of_nonneg ?_ (int.mul_const _) ?_
  · exact ae_of_all _ fun x => mul_nonneg (prod_nonneg fun i _ => mul_nonneg hv.le (exp_pos _).le)
      (integral_nonneg fun y => prod_nonneg fun j _ => mul_nonneg hv.le (exp_pos _).le)
  exact ae_of_all _ fun x => mul_le_mul_of_nonneg_left (bandUpper hk hv _)
    (prod_nonneg fun i _ => mul_nonneg hv.le (exp_pos _).le)
end TripleCount
#print axioms TripleCount.bridgeUpper

namespace TripleCount
open MeasureTheory Real
theorem bridgeLower {r k : ℕ} {v D t : ℝ} {A : Set (Times r)}
    (ha : MeasurableSet A) (pos : ∀ x ∈ A, ∀ i, 0 ≤ x i)
    (hk : 0 < k) (hv : 0 < v)
    (lo : ∀ x ∈ A, (k:ℝ)/2 ≤ v*(t-totalGap x-1))
    (near : ∀ x ∈ A, ∀ u ∈ Set.Icc (t-totalGap x-1) (t-totalGap x), (v*u-k)^2 ≤ D^2*k) :
    (∫ x in A, iidWeight v x) * (v*exp (-2-2*D^2)/√(k:ℝ)) ≤ together A k v t := by
  obtain ⟨e,int⟩ := togetherEq (k:=k) (v:=v) (t:=t) ha pos
  rw [e,←integral_mul_const]
  have p (x : Times r) : 0 ≤ iidWeight v x := Finset.prod_nonneg fun _ _ => mul_nonneg hv.le (exp_pos _).le
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (p x) (by positivity)) int ?_
  filter_upwards [ae_restrict_mem ha] with x hx
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < √(k:ℝ))).mpr
    (endpointProbability hk hv (lo x hx) (near x hx)).1) (p x)
end TripleCount
#print axioms TripleCount.bridgeLower
