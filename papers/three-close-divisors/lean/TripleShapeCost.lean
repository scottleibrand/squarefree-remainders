import TripleShapeEnergy
namespace TripleCount.Shape
open Real TripleEntropy AiryODE
noncomputable section
variable {v H x s : ℝ} {K i : ℕ}

theorem cost (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (c : Regime v H K) (hi : i < bendIndex v K)
    (p : s ∈ Set.Icc (1:ℝ) 2) (hs : |s-baseline v K i| ≤ 1/H)
    (hx : x ∈ Set.Icc (node K i) (node K (i+1))) :
    AiryODE.energy (s^2) (offer v H K i) ≤
      (if i+1 = bendIndex v K then allowance v else curvePrice v x + allowance v/H) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pc := c.pc
  have b := c.inBox hv hi
  have ps : 0 < s := zero_lt_one.trans_le p.1
  have po : 0 < offer v H K i := (box v c.pc).hu.trans_le b.1
  rw [energyEq]
  split
  · have y : s * offer v H K i ≤ ceiling v :=
      mul_le_mul p.2 b.2 po.le (by norm_num)
    exact (unitMono (mul_pos ps po).le y).trans (by
      unfold allowance;linarith only [unitNN (ceiling v)])
  · rename_i h
    have u : i+1 < bendIndex v K := by omega
    have z := compareProduct c hv eq u ps hs hx
    have step := belowBend hv eq (hx.2.trans
      ((nodeMono K u.le).trans (lastNode vp K c.pk)))
    have l : 1 ≤ flatBend x := le_trans ((le_div_iff₀ vp).mpr (by linarith [hv.2])) step
    rw [curveEq pc]
    refine unitComparison c.ph (mul_pos ps po).le ?_ z
    have a := div_le_div₀ (by norm_num : (0:ℝ) ≤ 2) (slopeUp x) pc
      (show centre v ≤ centre v*flatBend x from le_mul_of_one_le_right pc.le l)
    refine a.trans ?_
    unfold ceiling
    have m := div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 128) pc.le
    linarith only [m,show 0 < 128/centre v by positivity]

theorem cells (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) : Cells v := by
  intro ε he
  obtain ⟨w,ξ,_,px,sx,prep⟩ := Tent.realize hv eq he
  have pc := (centreRange hv eq).2.1
  have pos : 0 ≤ allowance v := mul_nonneg (by norm_num) (unitNN _)
  have g : log 3 ∈ Set.Icc (box v pc).a (box v pc).b :=
    ⟨show 1 ≤ log 3 by linarith [log_three_gt_d9],show log 3 ≤ 2 by linarith [log_three_lt_d9]⟩
  refine ⟨box v pc,allowance v,variation v,ξ,Tent.slack v,g,pos,variationNN pc,px,sx,?_⟩
  filter_upwards [prep,regime hv eq] with N ok reg
  intro K h
  have c := reg K h
  have a := ok K h
  have m := rangeS hv a
  refine ⟨Tent.schedule v w N K,offer v (heightScale N) K,a.shift,a.flat,
    turnBound hv c (fun i => (m i).1) a.shift.anti _ _,?_⟩
  intro i _ hi
  have ph : 0 < heightScale N := zero_lt_one.trans_le c.ph
  exact ⟨m i,c.inBox hv hi,(a.charges i).trans (dominates hv eq c.pk ph hi),
    fun x hx => cost hv eq c hi (m i) (a.close i) hx⟩
end
end TripleCount.Shape
#print axioms TripleCount.Shape.cost
#print axioms TripleCount.Shape.cells
