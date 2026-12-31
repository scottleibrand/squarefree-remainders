import FineMesh
/-! The fixed box lets us apply the same lower integral for every aperture.
This removes the changing probability constants in the lower construction. -/
namespace TripleCount.Fine
open Real Filter Finset TripleEntropy Occupation AiryODE
noncomputable section

variable {v : ℝ}

theorem bends (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∃ E : ℝ, 16 ≤ E ∧ 2*(v - log v) ≤ E ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ∈ counts v (duration N),
        schedule N n v 2 (width v) (1/10) (log 3) (heightScale N) (airyCost v)
          (E/L N) (Tent.aperture N/4) (Tent.slack v) (visitLoss v (1/8)) := by
  obtain ⟨B,V,A,hV,big⟩ := Shape.fixedMesh hv eq
  obtain ⟨C,M,_,pm,bound⟩ := lowerIntegral B zero_lt_one (by norm_num : (0:ℝ) < 2) hV
  let E := max 16 (max (2*(v-log v)) (A+C))
  have he : 16 ≤ E := le_max_left _ _
  have y : A + C ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨E,he,(le_max_left _ _).trans (le_max_right _ _),?_⟩
  have vp : 0 < v := lt_trans (by have := gp0;positivity : 0 < 1/log 3) hv.1
  filter_upwards [big E (by linarith),durationBounds,heightLimit.eventually (eventually_ge_atTop M),
    heightLimit.eventually (eventually_ge_atTop 1),lLimit.eventually (eventually_gt_atTop 0)]
    with N ok t large ph pl
  obtain ⟨ht,low,high⟩ := t
  have pc := cube (by linarith : 0 ≤ T N)
  intro n hn
  obtain ⟨K,q,rfl⟩ := countsNear hv eq ht hn
  obtain ⟨pk,pr,ar,p,u,round⟩ := slotBounds hv eq ht q
  obtain ⟨d,b,m,n,r,a,sch,energy⟩ := ok K q
  have w := bound (pm.trans_le large) large sch
  rw [r,pc] at w
  obtain ⟨j,z,jr,step,init,peak,zero,early,late,supp⟩ := a.shift
  refine ⟨K,bendIndex v K,slot v (duration N) K,j,d,z,_,pk,rfl,ar,by linarith,
    by rw [pc];linarith,by rw [pc];linarith,round,residual hv eq ht q,jr,?_,a.last,step,init,
    peak,zero,early,late,supp,pathsMeas measurableSet_Icc,?_,
    fixedVisits hv a.anti a.lo a.hi pr a.last ph,?_⟩
  · intro i _
    exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (a.lo i)) vp.le
  · exact fun _ hx => ⟨hx.1,hx.2.2⟩
  · refine le_trans (exp_le_exp.mpr ?_) w
    change -airyCost v * heightScale N - (5/6+E/L N)*L N ≤
      -(Bend.costSum d b m n / (heightScale N)^2) - 5/6*L N - C
    linarith only [y,energy,div_mul_cancel₀ E pl.ne']
end
end TripleCount.Fine
#print axioms TripleCount.Fine.bends
