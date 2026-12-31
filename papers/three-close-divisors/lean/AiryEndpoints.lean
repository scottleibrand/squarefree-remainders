import AiryRide

/-! From confinement and transport to the uniform integrated endpoint bounds.
The transport time is rounded up, so τ h⁻² steps suffice for any fixed τ>0. -/
noncomputable section
open Real Set MeasureTheory
open scoped RealInnerProductSpace
namespace AiryODE

theorem reserve {h τ : ℝ} {n : ℕ} (ht : 0 < τ) (hh : 0 < h) (hu : h ≤ 1)
    (enough : τ ≤ n*h^2) :
    ∃ k m : ℕ, k+m = n ∧ τ ≤ m*h^2 ∧ m*h^2 ≤ τ+1 := by
  let m := ⌈τ/h^2⌉₊
  have hp := sq_pos_of_pos hh
  have le : m ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hp).mpr enough)
  refine ⟨n-m,m,Nat.sub_add_cancel le,(div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  have a := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ht.le hp.le)).le hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at a
  exact a.trans (add_le_add le_rfl (by nlinarith))

theorem Region.scale_pair {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ]
    (I J : Region) {h : ℝ} (hh : 0 < h) (U : Space ρ →L[ℝ] Space ρ) :
    ⟪I.vec ρ hh,U (J.vec ρ hh)⟫ = h*⟪I.flag ρ hh,U (J.flag ρ hh)⟫ := by
  rw [Region.vec,Region.vec,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq,sq_sqrt hh.le]

theorem Region.op_upper {ρ : Measure ℝ} [IsLocallyFiniteMeasure ρ]
    (I J : Region) (grid : Grid ρ) {h : ℝ} (hh : 0 < h) (hu : h ≤ 1)
    (U : Space ρ →L[ℝ] Space ρ) :
    h*⟪I.flag ρ hh,U (J.flag ρ hh)⟫ ≤ I.size * J.size * ‖U‖ := by
  rw [← I.scale_pair J hh]
  refine (real_inner_le_norm _ _).trans
    ((mul_le_mul (I.norm grid hh hu) (U.le_opNorm _) (norm_nonneg _) I.size_pos.le).trans ?_)
  rw [mul_comm ‖U‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (J.norm grid hh hu) I.size_pos.le) (norm_nonneg _)

namespace Launch
variable {Ω : Type*} [MeasurableSpace Ω] {l b A M α V τ : ℝ}
  {J : Region} (g : Launch Ω l b A M α V J)

theorem endpoints (I : Region) (ht : 0 < τ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ {ρ : Measure ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
      [ρ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure ρ] (_ : Grid ρ)
      {h : ℝ} (s : g.Small h) (_ : h ≤ δ)
      (j : ℕ → Step ρ μ l b A M) (n : ℕ),
      (∀ i < n, α ≤ (j i).a) → tv j n ≤ V → τ ≤ n*h^2 →
      c * exp (-(2*g.chargeLoss)*(n*h^3)) ≤
        h*⟪I.flag ρ s.mesh.pos,product j s.mesh.pos n (J.flag ρ s.mesh.pos)⟫ := by
  obtain ⟨K,away,k⟩ := g.capture
  obtain ⟨c,δ,hc,hδ,move⟩ := I.transport (Ω := Ω) (l := l) K away ht
    (g.hl.trans_le g.hlb) g.low g.ha g.hm
  have dp := g.dom.pos
  have gp := g.amount_pos 0
  have w := sub_pos.mpr J.gap
  refine ⟨c * (g.amount 0/(2*g.D)),min δ ((J.hi-J.lo)/4),by positivity,by positivity,?_⟩
  intro ρ μ inst inst' inst'' grid h s hu j n low var time
  have hh := s.mesh.pos
  obtain ⟨i,m,rfl,e,f⟩ := reserve ht hh s.mesh.unit time
  have u := le_min_iff.mp hu
  have y : 4*h ≤ J.hi-J.lo := by linarith only [u.2]
  have im := Nat.le_add_right i m
  have t : (i:ℝ)*h^3 ≤ (↑(i+m : ℕ):ℝ)*h^3 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr im) (by positivity)
  have a := k grid s y j i (fun x hx => low x (hx.trans_le im)) ((tv_mono j im).trans var) t
  have b := move grid hh u.1 m e f (fun x => j (i+x))
    (fun x hx => low (i+x) (Nat.add_lt_add_left hx i)) _
    (product_pos j hh i (J.positive ρ hh))
  rw [← I.scale_pair J hh]
  have split : product j hh (i+m) (J.vec ρ hh) =
      product (fun x => j (i+x)) hh m (product j hh i (J.vec ρ hh)) :=
    restart j hh _ i m
  rw [split]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left a hc.le).trans b)
  unfold amount
  rw [show g.q-2*(↑(i+m : ℕ)*h^3)*g.chargeLoss-g.budgetAt V =
      (g.q-2*0*g.chargeLoss-g.budgetAt V)+-(2*g.chargeLoss)*(↑(i+m : ℕ)*h^3) by ring,exp_add]
  exact le_of_eq (by ring)

#print axioms reserve
#print axioms Region.op_upper
#print axioms endpoints
end Launch
end AiryODE
