import FineScale
/-! Uniform version of Publish's TripleTentRealize. -/
namespace TripleCount.Tent
open Real TripleEntropy Filter Occupation
noncomputable section
variable {v E : ℝ}

theorem adaptive (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) (e : 8 ≤ E) :
    ∀ᶠ N : ℕ in atTop, 0 < aperture N/4 ∧ aperture N/4 ≤ 1/10 ∧
      ∀ K, near v (duration N) K →
        Witness v (E/L N) (aperture N/4) N K (schedule v (aperture N) N K) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have q : 1 ≤ 1/v := (le_div_iff₀ vp).mpr (by linarith [hv.2])
  have pc := (centreRange hv eq).2.1
  filter_upwards [apertureBounds hv eq,durationBounds,
    heightLimit.eventually (eventually_ge_atTop 1),
    lLimit.eventually (eventually_gt_atTop 0)] with N ok dt ph hl
  obtain ⟨pw,sw,sx,gap,large,room⟩ := ok
  let w := aperture N
  let ε := E/L N
  have px : 0 < w/4 := by unfold w; positivity
  have pm : 0 < w^2/8 := by unfold w; positivity
  have se : 8*w ≤ ε := by
    unfold w aperture ε
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right e hl.le
  refine ⟨px,sx,?_⟩
  intro K h
  have pk := (slotBounds hv eq dt.1 h).1
  obtain ⟨loc,a,b⟩ := explicitLocation hv eq pw gap pk (room K h)
  have pt : 0 < T N := by linarith [dt.1,dt.2.2]
  have m := sizes pc pm pk hl.le ph large (by rw [cube pt.le];exact dt.2.1) pt.le h a b
  have pu : 0 ≤ firstSize v w N K := div_nonneg (by positivity) loc.first.le
  have pv : 0 ≤ lastSize v w N K := div_nonneg (by positivity) loc.last.le
  have t : Tight w (1/v) (log 3) (firstSize v w N K) (lastSize v w N K) ε :=
    ⟨q,pw.le,gap,se,pu,pv,m.trans (one_div_le_one_div_of_le zero_lt_one ph |>.trans (by norm_num))⟩
  have band (i) := t.bounds (baseBand hv pk i)
  refine ⟨adjusted hv eq pk pt hl.le dt.2.1 h px loc t,?_,band,?_,?_⟩
  · intro i hi
    rw [schedule,straight hv eq pk hi,t.right]
  · intro i
    exact (deviation pw.le pu pv).trans ((mul_le_of_le_one_right (add_nonneg pu pv) sw).trans m)
  · intro i
    have r := baseMono pk v (Nat.le_succ i)
    have x := q.trans (baseBand hv pk i).1
    have y := q.trans (baseBand hv pk (i+1)).1
    have l := chargeRatio pw.le sw pu pv x y r (q.trans (band i).1) (q.trans (band (i+1)).1)
    refine l.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl m) _
    · exact sub_nonneg.mpr ((inv_le_inv₀ (by linarith) (by linarith)).mpr r)
end
end TripleCount.Tent
#print axioms TripleCount.Tent.adaptive
