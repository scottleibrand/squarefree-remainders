import TripleBendLink

namespace TripleCount
open Real Filter TripleEntropy Occupation AiryODE
noncomputable section

/-- The remaining input is deterministic. b is a comparison array, allowed
to dominate H^3 times the rate increment even at either end of the bend.
D,V,B and the additive cost A are fixed before N and K are chosen. -/
def MeshGoal (v cost : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (B : Bend.Box) (τ D V A ξ R : ℝ),
    0 < τ ∧ 0 < D ∧ 0 ≤ V ∧ 0 < ξ ∧ ξ ≤ 1/10 ∧
    ∀ᶠ N : ℕ in atTop, ∀ K, near v (duration N) K →
      ∃ (s b : ℕ → ℝ) (σ : ℝ) (m n : ℕ),
        m+n = bendIndex v K ∧ Adjusted v ε ξ R N K s ∧
        Bend.Schedule B τ D V (heightScale N) σ s (fee s) b m n ∧
        Bend.costSum s b m n / (heightScale N)^2 ≤ cost*heightScale N + ε/2*L N + A

theorem meshCentred {v cost : ℝ} (h : MeshGoal v cost) : Centred v cost := by
  intro ε he
  obtain ⟨B,τ,D,V,A,ξ,R,pt,pD,hV,px,sx,big⟩ := h ε he
  obtain ⟨C,M,_,pm,bound⟩ := lowerIntegral B pt pD hV
  refine ⟨ξ,R,px,sx,?_⟩
  filter_upwards [big,heightLimit.eventually (eventually_ge_atTop M),
    tLimit.eventually (eventually_ge_atTop 0),
    lLimit.eventually (eventually_ge_atTop ((A+C)/(ε/2)))] with N ok large p l
  intro K hk
  obtain ⟨s,b,σ,m,n,r,a,sch,energy⟩ := ok K hk
  refine ⟨s,a,?_⟩
  have w := bound (pm.trans_le large) large sch
  rw [r,cube p] at w
  refine le_trans (exp_le_exp.mpr ?_) w
  have lo := (div_le_iff₀ (by positivity : 0 < ε/2)).mp l
  change -cost * heightScale N - (5/6+ε)*L N ≤
    -(Bend.costSum s b m n / (heightScale N)^2) - 5/6*L N - C
  linarith only [lo,energy]

theorem meshLower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : MeshGoal v cost) :
    Lower (TripleCount.price (leadingCost v) cost (polynomial v)) L :=
  centredLower hv eq (meshCentred h)

theorem meshPower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : MeshGoal v cost)
    (u : Upper (TripleCount.price (leadingCost v) cost (polynomial v)) L) :
    Band exceptions (fun N => log N - TripleCount.price (leadingCost v) cost (polynomial v) N) L :=
  power (meshLower hv eq h) u
end
end TripleCount
#print axioms TripleCount.meshCentred
#print axioms TripleCount.meshLower
#print axioms TripleCount.meshPower
