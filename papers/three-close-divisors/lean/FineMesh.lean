import FineRealize
/-! Keep the comparison box and variation budget fixed as E/L tends to zero.
Combines the cell bounds from TripleShapeCost and TripleAiryCells. -/
namespace TripleCount.Shape
open Real Filter TripleEntropy Occupation AiryODE
noncomputable section

theorem fixedMesh {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∃ (B : Bend.Box) (V A : ℝ), 0 ≤ V ∧ ∀ E : ℝ, 8 ≤ E →
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
      ∃ (s b : ℕ → ℝ) (m n : ℕ),
        m+n = bendIndex v K ∧ Adjusted v (E/L N) (Tent.aperture N/4) (Tent.slack v) N K s ∧
        Bend.Schedule B 1 2 V (heightScale N) (log 3) s (fee s) b m n ∧
        Bend.costSum s b m n / (heightScale N)^2 ≤ airyCost v*heightScale N + A := by
  have vp : 0 < v := lt_trans (by have := gp0;positivity : 0 < 1/log 3) hv.1
  have pc := (centreRange hv eq).2.1
  have pos : 0 ≤ allowance v := mul_nonneg (by norm_num) (unitNN _)
  have g : log 3 ∈ Set.Icc (box v pc).a (box v pc).b :=
    ⟨show 1 ≤ log 3 by linarith [log_three_gt_d9],show log 3 ≤ 2 by linarith [log_three_lt_d9]⟩
  refine ⟨box v pc,variation v,edgeLoss v (allowance v)+allowance v,variationNN pc,?_⟩
  intro E e
  filter_upwards [Tent.adaptive hv eq e,regime hv eq,blockLengths hv eq,durationBounds,
    heightLimit.eventually (eventually_ge_atTop 1)] with N ok reg len t ph
  intro K hk
  obtain ⟨pk,r,first,wide,short,long,last⟩ := len K hk
  have c := reg K hk
  have a := ok.2.2 K hk
  have p := rangeS hv a
  let s := Tent.schedule v (Tent.aperture N) N K
  let b := offer v (heightScale N) K
  have bp : 0 < heightScale N := zero_lt_one.trans_le ph
  refine ⟨s,b,straightEnd K,curvedCount v K,r,a.shift,?_,?_⟩
  · refine ⟨g,first,wide,short,?_,?_,by rw [one_mul];exact long,last,
      turnBound hv c (fun i => (p i).1) a.shift.anti _ _,?_⟩
    · intro i hi
      exact ⟨a.flat i hi.le,by unfold s;rw [fee,a.flat i hi.le,a.flat _ hi,sub_self]⟩
    · intro i _ up
      rw [r] at up
      exact ⟨p i,c.inBox hv up⟩
    · intro i _ up
      rw [r] at up
      have hp (k) : 0 < s k := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (a.shift.lo k)) vp.le
      exact ⟨Bend.reciprocal_nn a.shift.anti hp i,(a.charges i).trans (dominates hv eq c.pk bp up)⟩
  · have time : duration N ≤ heightScale N^3 := by
      rw [cube (by linarith [t.1,t.2.2] : 0 ≤ T N)]
      exact t.2.2
    have w := lastPrice (s:=s) (b:=b) hv eq pk ph pos time hk r last
      (fun i _ hi x hx => cost hv eq c hi (p i) (a.close i) hx)
    linarith only [w]
end
end TripleCount.Shape
#print axioms TripleCount.Shape.fixedMesh
