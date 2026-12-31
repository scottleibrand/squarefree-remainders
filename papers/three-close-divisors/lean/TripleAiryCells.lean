import TripleLastCharge
namespace TripleCount
open Real Filter TripleEntropy Occupation AiryODE
noncomputable section

/-- Uniform deterministic comparison on the curved cells. The same box
can be used throughout. All constants may depend on ε. -/
def Cells (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : Bend.Box) (D V ξ R : ℝ),
    log 3 ∈ Set.Icc B.a B.b ∧ 0 ≤ D ∧ 0 ≤ V ∧ 0 < ξ ∧ ξ ≤ 1/10 ∧
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
      ∃ (s b : ℕ → ℝ), Adjusted v ε ξ R N K s ∧
        (∀ i ≤ straightEnd K, s i = log 3) ∧
        Bend.turn s b (straightEnd K) (curvedCount v K) ≤ V ∧
        ∀ i, straightEnd K ≤ i → i < bendIndex v K →
          s i ∈ Set.Icc B.a B.b ∧ b i ∈ Set.Icc B.u B.v ∧
          fee s i ≤ Bend.scaled b (heightScale N) i ∧
          ∀ x ∈ Set.Icc (node K i) (node K (i+1)),
            AiryODE.energy ((s i)^2) (b i) ≤
              (if i+1 = bendIndex v K then D else curvePrice v x + D/heightScale N)

theorem cellsGoal {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Cells v) : MeshGoal v (airyCost v) := by
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  intro ε he
  obtain ⟨B,D,V,ξ,R,mem,pd,pv,px,sx,big⟩ := h ε he
  refine ⟨B,1,2,V,edgeLoss v D+D,ξ,R,zero_lt_one,by norm_num,pv,px,sx,?_⟩
  filter_upwards [big,blockLengths hv eq,durationBounds,
    heightLimit.eventually (eventually_ge_atTop 1),lLimit.eventually (eventually_ge_atTop 0)]
    with N ok len t ph pl
  intro K hk
  obtain ⟨pk,r,first,wide,short,long,last⟩ := len K hk
  obtain ⟨s,b,a,flat,tv,cell⟩ := ok K hk
  refine ⟨s,b,log 3,straightEnd K,curvedCount v K,r,a,?_,?_⟩
  · refine ⟨mem,first,wide,short,?_,?_,by rw [one_mul];exact long,last,tv,?_⟩
    · intro i hi
      exact ⟨flat i hi.le,by rw [fee,flat i hi.le,flat _ hi,sub_self]⟩
    · intro i lo up
      rw [r] at up
      exact ⟨(cell i lo up).1,(cell i lo up).2.1⟩
    · intro i lo up
      rw [r] at up
      have pos (k) : 0 < s k := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (a.lo k)) vp.le
      exact ⟨Bend.reciprocal_nn a.anti pos i,(cell i lo up).2.2.1⟩
  · have time : duration N ≤ heightScale N^3 := by
      rw [cube (by linarith [t.1,t.2.2] : 0 ≤ T N)]
      exact t.2.2
    have w := lastPrice (s:=s) (b:=b) hv eq pk ph pd time hk r last
      (fun i l u => (cell i l u).2.2.2)
    linarith only [w,mul_nonneg (half_pos he).le pl]

theorem cellsLower {v : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Cells v) :
    Lower (TripleCount.price (leadingCost v) (airyCost v) (polynomial v)) L :=
  meshLower hv eq (cellsGoal hv eq h)
end
end TripleCount
#print axioms TripleCount.cellsGoal
#print axioms TripleCount.cellsLower
