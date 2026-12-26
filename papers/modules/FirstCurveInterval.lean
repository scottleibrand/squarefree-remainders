import FirstCurveControl

/-! Running averages of bounded observations have no missing intermediate
cluster values. At a late crossing a single new observation cannot overshoot
the target by much. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}

variable {g : ℕ → ℝ}

lemma bounds (ok : Stopping.unit g) :
    IsBoundedUnder (· ≤ ·) atTop (firstN g) ∧ IsBoundedUnder (· ≥ ·) atTop (firstN g) := by
  have h : ∀ᶠ m in atTop, 0 ≤ firstN g m ∧ firstN g m ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0] with m p
    exact DyadicEdge.in_avg (g:=fun j => g (2*j+1)) p (fun j _ => ok j)
  exact ⟨isBoundedUnder_of_eventually_le (h.mono fun _ a => a.2),
    isBoundedUnder_of_eventually_ge (h.mono fun _ a => a.1)⟩

lemma here (ok : Stopping.unit g) (point : cluster (firstN g) z) :
    liminf (firstN g) atTop ≤ z ∧ z ≤ limsup (firstN g) atTop := by
  obtain ⟨up,lo⟩ := bounds ok
  obtain ⟨n,mono,lim⟩ := point
  constructor
  · refine (liminf_le_iff' up.isCoboundedUnder_ge lo).mpr fun y lt => ?_
    refine frequently_atTop.mpr fun a => ?_
    obtain ⟨i,le,l⟩ := ((mono.tendsto_atTop.eventually (eventually_ge_atTop a)).and
      (lim.eventually (gt_mem_nhds lt))).exists
    exact ⟨n i,le,l.le⟩
  refine (le_limsup_iff' lo.isCoboundedUnder_le up).mpr fun y lt => ?_
  refine frequently_atTop.mpr fun a => ?_
  obtain ⟨i,le,l⟩ := ((mono.tendsto_atTop.eventually (eventually_ge_atTop a)).and
    (lim.eventually (lt_mem_nhds lt))).exists
  exact ⟨n i,le,l.le⟩

lemma step_size (ok : Stopping.unit g) (p : 0 < m) :
    firstN g (m+1) ≤ firstN g m + 1/(m:ℝ) := by
  have x : 0 ≤ firstN g m :=
    (DyadicEdge.in_avg (g:=fun j => g (2*j+1)) p (fun j _ => ok j)).1
  have c : (m:ℝ) * firstN g m = ∑ j ∈ range m, g (2*j+1) :=
    mul_div_cancel₀ _ (by positivity)
  conv => lhs;rw [firstN,sum_range_succ,← c,Nat.cast_add,Nat.cast_one]
  rw [div_le_iff₀ (by positivity),add_mul,mul_add,mul_add,
    div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  have nz : 0 ≤ 1/(m:ℝ) := by positivity
  linarith only [x,nz,(ok m).2]

lemma interval (ok : Stopping.unit g) (z : ℝ) :
    cluster (firstN g) z ↔ liminf (firstN g) atTop ≤ z ∧ z ≤ limsup (firstN g) atTop := by
  refine ⟨here ok,?_⟩
  rintro ⟨l,u⟩
  obtain ⟨up,lo⟩ := bounds ok
  suffices MapClusterPt z atTop (firstN g) from this.tendsto_subseq
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp hs
  refine frequently_atTop.mpr fun N => ?_
  have enough := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop 1
  have small := enough.eventually (gt_mem_nhds (half_pos ep))
  have low := (liminf_le_iff' up.isCoboundedUnder_ge lo).mp l (z+ε/2) (by linarith)
  have high := (le_limsup_iff' lo.isCoboundedUnder_le up).mp u (z-ε/2) (by linarith)
  obtain ⟨i,near,⟨np,big⟩,ip⟩ := (low.and_eventually
    (((eventually_ge_atTop N).and small).and (eventually_gt_atTop 0))).exists
  obtain ⟨j,ge,hj⟩ := frequently_atTop.mp high i
  have ex : ∃ m, i ≤ m ∧ z-ε/2 ≤ firstN g m := ⟨j,ge,hj⟩
  let m := Nat.find ex
  obtain ⟨above,passes⟩ := Nat.find_spec ex
  have top : firstN g m < z+ε := by
    by_cases h : m=i
    · rw [h];linarith
    have l : i ≤ m-1 := by unfold m at *;omega
    have notyet : firstN g (m-1) < z-ε/2 := lt_of_not_ge
      fun y => (Nat.find_min ex (show m-1 < m by omega)) ⟨l,y⟩
    have small' := (one_div_le_one_div_of_le (by positivity : (0:ℝ) < i)
      (Nat.cast_le.mpr l)).trans_lt big
    have step := step_size ok (ip.trans_le l)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at step
    linarith only [step,notyet,small',ep]
  refine ⟨m,np.trans above,ball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  change z-ε/2 ≤ firstN g m at passes
  constructor <;> linarith only [top,passes,ep]

#print axioms interval

end
end FirstCurve
