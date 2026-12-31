import TripleSuffix
namespace TripleCount
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section

def gapLaw (m : ℕ) (v : ℝ) : Measure (Times m) :=
  MeasureTheory.volume.withDensity fun x => ENNReal.ofReal (iidWeight v x)

variable {v a : ℝ} {m : ℕ}
lemma lawEval (hv : 0 < v) {A : Set (Times m)} (ha : MeasurableSet A) :
    (gapLaw m v).real A = ∫ x in A, iidWeight v x := by
  rw [measureReal_def,gapLaw,withDensity_apply _ ha]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun _ => prod_nonneg fun _ _ => mul_nonneg hv.le (exp_pos _).le))
    (densityCont v m).aestronglyMeasurable).symm

def revCut {r n : ℕ} (h : r ≤ n) : Split r (n-r) n :=
  (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))).trans Fin.revPerm

def reverseSum {r n : ℕ} (x : Times n) (h : r ≤ n) :=
  ∑ i : Fin r, x (Fin.rev ⟨i.val,lt_of_lt_of_le i.isLt h⟩)

lemma revSumEq {r n : ℕ} (x : Times n) (h : r ≤ n) :
    totalGap (splitAt (revCut h) x).1 = reverseSum x h := rfl

def endEvent (m : ℕ) (t v a D : ℝ) (r : ℕ) :=
  if h : r ≤ m+1 then firstEvent (revCut h) (failure r v a D) ∩ finishSet (m+1) t else ∅
def outside (m : ℕ) (t v a D : ℝ) :=
  ⋃ r ∈ range (m+2), endEvent m t v a D r
def margin (v a D : ℝ) :=
  penalty v a * exp (-slack v a*D) / (1-exp (-(lossRate v a/2)))

lemma outsideMeas (m : ℕ) (t v a D : ℝ) : MeasurableSet (outside m t v a D) := by
  apply MeasurableSet.biUnion (countable_toSet _)
  intro r _
  unfold endEvent
  split
  · exact (firstMeas _ failureMeas).inter (finishMeas _ _)
  · exact MeasurableSet.empty

theorem outsideCost (hv : 0 < v) (ha : 0 < a) (ne : v*a ≠ 1) (m : ℕ) (t D : ℝ) :
    (gapLaw (m+1) v).real (outside m t v a D) * √(m:ℝ) ≤ margin v a D := by
  have h := (decayRate hv ha ne).1
  let y := exp (-(lossRate v a/2))
  have p : 0 < y := exp_pos _
  have u : y < 1 := exp_lt_one_iff.mpr (by linarith)
  have q : 0 ≤ penalty v a := by unfold penalty;positivity
  have c := measureReal_biUnion_finset_le (μ:=gapLaw (m+1) v) (range (m+2)) (endEvent m t v a D)
  refine (mul_le_mul_of_nonneg_right c (sqrt_nonneg _)).trans ?_
  rw [sum_mul]
  have z : ∑ r ∈ range (m+2), y^r ≤ 1/(1-y) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-y),geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  refine le_trans ?_ (show penalty v a * exp (-slack v a*D) *
      (∑ r ∈ range (m+2), y^r) ≤ margin v a D from
    (mul_le_mul_of_nonneg_left z (by positivity)).trans_eq (by unfold y margin;ring))
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have b : r ≤ m+1 := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [endEvent,dite_eq_left b,lawEval hv ((firstMeas _ failureMeas).inter (finishMeas _ _))]
  unfold y
  rw [←exp_nat_mul,mul_comm (r:ℝ)]
  exact oneBlock (revCut b) hv ha ne t D

theorem marginZero (hv : 0 < v) (ha : 0 < a) (ne : v*a ≠ 1) :
    Tendsto (margin v a) atTop (𝓝 0) := by
  have s := (decayRate hv ha ne).2
  have h : Tendsto (fun D : ℝ => exp (-slack v a*D)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos s))
  change Tendsto (fun D => penalty v a * exp (-slack v a*D) / (1-exp (-(lossRate v a/2)))) atTop (𝓝 0)
  simpa only [mul_zero,zero_div] using (h.const_mul (penalty v a)).div_const (1-exp (-(lossRate v a/2)))

end
end TripleCount
#print axioms TripleCount.outsideCost
#print axioms TripleCount.marginZero

namespace TripleCount
open MeasureTheory Finset Real Filter
open scoped Topology
noncomputable section

def retainEnd (m : ℕ) (t v a b D : ℝ) (E : Set (Times (m+1))) :=
  E \ (outside m t v a D ∪ outside m t v b D)

theorem retainSpec {m r : ℕ} {x : Times (m+1)} {t v a b D : ℝ} {E : Set (Times (m+1))}
    (lo : v*a < 1) (hi : 1 < v*b) (pa : 0 < a) (pb : 0 < b)
    (sub : E ⊆ finishSet (m+1) t) (h : x ∈ retainEnd m t v a b D E) (hr : r ≤ m+1) :
    a*r-D ≤ reverseSum x hr ∧ reverseSum x hr ≤ b*r+D := by
  have g := sub h.1
  have avoid (z : ℝ) (bad : x ∉ outside m t v z D) :
      -slack v z*D < (z⁻¹-v)*(reverseSum x hr-z*r) := by
    by_contra! q
    apply bad
    refine Set.mem_iUnion₂.mpr ⟨r,mem_range.mpr (Nat.lt_succ_of_le hr),?_⟩
    rw [endEvent,dite_eq_left hr]
    exact ⟨⟨g.1,((splitSign (revCut hr) x).mp g.1).1,q⟩,g⟩
  have p := avoid a (fun u => h.2 (Or.inl u))
  have q := avoid b (fun u => h.2 (Or.inr u))
  have u : 0 < a⁻¹-v := by rw [sub_pos,←one_div,lt_div_iff₀ pa];exact lo
  have z : b⁻¹-v < 0 := by rw [sub_neg,←one_div,div_lt_iff₀ pb];exact hi
  rw [slack,abs_of_pos u] at p
  rw [slack,abs_of_neg z] at q
  constructor
  · apply le_of_mul_le_mul_left _ u
    linarith
  · apply le_of_mul_le_mul_left _ (neg_pos.mpr z)
    linarith

theorem uniformReverse {v a b ε : ℝ} (hv : 0 < v) (pa : 0 < a) (pb : 0 < b)
    (lo : v*a < 1) (hi : 1 < v*b) (he : 0 < ε) :
    ∀ᶠ D in atTop, ∀ (m : ℕ) (t : ℝ) (E : Set (Times (m+1))), MeasurableSet E →
    (∫ x in E, iidWeight v x)*√(m:ℝ) - ε ≤
      (∫ x in retainEnd m t v a b D E, iidWeight v x)*√(m:ℝ) := by
  have small := (marginZero hv pa lo.ne).add (marginZero hv pb hi.ne')
  filter_upwards [small.eventually (gt_mem_nhds (show 0+0 < ε by linarith))] with D hd
  intro m t E me
  have a' := outsideCost hv pa lo.ne m t D
  have b' := outsideCost hv pb hi.ne' m t D
  let μ := gapLaw (m+1) v
  let U := outside m t v a D ∪ outside m t v b D
  have br : μ.real E ≤ μ.real (E \ U) + (μ.real (outside m t v a D) + μ.real (outside m t v b D)) := by
    have r : E = (E \ U) ∪ (E ∩ U) := by ext; simp
    have z := measureReal_union_le (μ:=μ) (E \ U) (E ∩ U)
    rw [← r] at z
    have s : μ.real (E ∩ U) ≤ μ.real U := by
      refine measureReal_mono Set.inter_subset_right ?_
      have mU : MeasurableSet U := (outsideMeas _ _ _ _ _).union (outsideMeas _ _ _ _ _)
      have inU : ∀ x ∈ U, ∀ i, 0 ≤ x i := by
        have part (c : ℝ) (x) (h : x ∈ outside m t v c D) : ∀ i, 0 ≤ x i := by
          obtain ⟨i,hi,g⟩ := Set.mem_iUnion₂.mp h
          rw [endEvent,dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))] at g
          exact g.1.1
        exact fun x h => h.elim (part a x) (part b x)
      rw [show μ = gapLaw (m+1) v from rfl,gapLaw,withDensity_apply _ mU]
      exact ((lintegral_mono (fun x => Real.ofReal_le_enorm (iidWeight v x))).trans_lt (iidInt hv inU).hasFiniteIntegral).ne
    exact z.trans (add_le_add le_rfl (s.trans (measureReal_union_le _ _)))
  rw [retainEnd,←lawEval hv me,←lawEval hv (me.diff
    ((outsideMeas m t v a D).union (outsideMeas m t v b D)))]
  change margin v a D + margin v b D < ε at hd
  unfold μ U at br
  linarith only [mul_le_mul_of_nonneg_right br (sqrt_nonneg (m:ℝ)),a',b',hd]

end
end TripleCount
#print axioms TripleCount.retainSpec
#print axioms TripleCount.uniformReverse

namespace TripleCount
open MeasureTheory Filter Real
theorem terminalWindow {v a b : ℝ} (hv : 0 < v) (pa : 0 < a) (pb : 0 < b)
    (lo : v*a < 1) (hi : 1 < v*b) (C : ℝ) :
    ∀ᶠ D in atTop, ∀ (m : ℕ), 0 < m → ∀ t : ℝ, (m:ℝ)/2 ≤ v*(t-1) →
      (∀ y ∈ Set.Icc (t-1) t, (v*y-m)^2 ≤ C^2*m) →
      ∃ E : Set (Times (m+1)), MeasurableSet E ∧ E ⊆ finishSet (m+1) t ∧
        (∀ x ∈ E, ∀ r, ∀ hr : r ≤ m+1, a*r-D ≤ reverseSum x hr ∧ reverseSum x hr ≤ b*r+D) ∧
        v*exp (-2-2*C^2)/2 ≤ (∫ x in E, iidWeight v x)*√(m:ℝ) := by
  filter_upwards [uniformReverse hv pa pb lo hi
    (by positivity : 0 < v*exp (-2-2*C^2)/2)] with D h
  intro m hm t l n
  refine ⟨retainEnd m t v a b D (finishSet (m+1) t),
    (finishMeas _ _).diff ((outsideMeas _ _ _ _ _).union (outsideMeas _ _ _ _ _)),
    fun x hx => hx.1,fun x hx _ hr => retainSpec lo hi pa pb Set.Subset.rfl hx hr,?_⟩
  refine le_trans ?_ (h m t _ (finishMeas _ _))
  unfold finishSet
  linarith only [(endpointProbability hm hv l n).1]
end TripleCount
#print axioms TripleCount.terminalWindow
