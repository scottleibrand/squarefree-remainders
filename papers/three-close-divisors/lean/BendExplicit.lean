import BendPayment
namespace TripleBend
open Classical Real Filter CapHistory TripleCount Tangent
open scoped Topology
noncomputable section
variable {v w : ℝ}

lemma allowanceEventually (h : RootRate v) :
    ∀ᶠ T : ℝ in atTop, 16*reserve T ≤ saving v/2 := by
  have a : 0 < saving v/2/16 := by have := savePos h;positivity
  filter_upwards [reserveLim.eventually (gt_mem_nhds a)] with T u
  linarith only [show reserve T < saving v/2/16 from u]

theorem slotTight (h : RootRate v) (hw : 0 < w) :
    ∃ B : ℝ, ∀ᶠ T : ℝ in atTop,
      ∃ (q : Slope) (r : Schedule) (c : ℝ), ∀ N, ∀ mid : Middle T N,
        ∀ i ∈ CapHistory.slots T N, CapHistory.price (rule mid q (r N) i) T w i.2.val CapHistory.slack i.1.val (padded 0).1 ≤
          slotTarget (leadingCost v) (airyCost v) (powerTerm v) (exponent v B T)
            T (drift v/2) (saving v/2) c i.1 i.2 := by
  obtain ⟨D,p,walks⟩ := tightWalk h
  obtain ⟨B,_,op⟩ := payment hw p
  refine ⟨B,?_⟩
  filter_upwards [ready h,tightSlack,walks,allowanceEventually h,
    eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with T fit sh wa drain t z
  have tp := zero_lt_one.trans_le t
  refine ⟨h.slope,fit.schedule,drift v/2/√T*(centre v*T),?_⟩
  intro N mid i hi
  have b : balanced N T i.1.val i.2.val := (Finset.mem_filter.mp hi).2
  have j := horizonEarly h.slope.lo h.slope.hi mid.large (Nat.le_of_lt_succ i.1.isLt)
  have eq : horizon h.slope.s i.1 = bendIndex v i.1 := cutExact v i.1
  rw [eq] at j
  obtain ⟨k,lo,up⟩ := slotRange h mid i
  have chart' := chart h fit t k i.2.val
  rw [←eq] at chart'
  refine (slotPrice mid h.slope fit hw i chart').trans ?_
  rw [eq,slotBill h tp,walkPrice]
  have p := fit.pos
  have l : 0 < log T := by linarith
  apply billProduct _ _ (walkNN (ratesPos h i.1) _ _ _ _) (by positivity)
    (sqrt_pos.mpr tp) (overheadBound hw t z mid i.2 CapHistory.slack)
    (envelopeBound h t z b (sh i.2) j.le lo up)
    (wa i.1 i.2 k) (op T t z i.2) (tightTotal h t l drain b)
  · have r := (exp_pos _).le.trans
      (tariffFloor hw (Nat.cast_nonneg i.2.val) CapHistory.slack (8*soften T) 0 N)
    have e := secondPos p
    have an := startPos t i.2.val
    unfold overhead tabFactor;positivity
  · unfold tiltEnvelope; positivity

def charge (v T : ℝ) := tripleCost (leadingCost v) (airyCost v) (powerTerm v) T

theorem timeTight (h : RootRate v) (hw : 0 < w) :
    ∃ G : ℝ, ∀ᶠ T : ℝ in atTop, ∃ (q : Slope) (r : Schedule),
      centerPrice T 0 w q r ≤ exp (-charge v T + 14*log (log T) + G) := by
  obtain ⟨B,b⟩ := slotTight h hw
  let d := drift v/2
  let f := saving v/2
  have a := half_pos (positiveDrift h)
  have s := half_pos (savePos h)
  have p : 0 < boxConstant d f := by
    have u := spreadPos (TripleEntropy.gp0)
    have j := spreadPos a
    have k := spreadPos s
    unfold boxConstant d f;positivity
  refine ⟨allowanceLog v B + log (boxConstant d f),?_⟩
  filter_upwards [b,eventually_gt_atTop (1:ℝ)] with T j t
  obtain ⟨q,r,c,o⟩ := j
  refine ⟨q,r,(centerBound a s t.le o).trans_eq ?_⟩
  rw [exp_add _ (allowanceLog v B + _),exp_add (allowanceLog v B),exp_log p,←mul_assoc,←exp_add]
  congr 2
  rw [exponent, div_mul_cancel₀ _ (log_pos t).ne',charge]
  ring

end
end TripleBend
#print axioms TripleBend.timeTight
