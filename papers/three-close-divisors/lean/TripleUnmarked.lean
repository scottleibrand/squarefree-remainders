import TripleConcave
namespace TripleCount
open Real Filter Finset TripleEntropy Occupation
noncomputable section

/-- The sole probability estimate is now the unmarked survival integral
through the bend. Extend the mean sequence by the constant inverse rate. -/
def bendEvent (N n : ℕ) (v B C δ W H cost ε ξ R : ℝ) :=
  ∃ (K r m j : ℕ) (d z : ℕ → ℝ),
    0 < r ∧ 0 < K ∧ r = bendIndex v K ∧ r+(m+1)=n ∧
    (n:ℝ) ≤ B*T N ∧ (n:ℝ) ≤ B*H^3 ∧ δ*H^3 ≤ m ∧
    |log 3*n-(duration N+log (3/2)*K)| ≤ W ∧
    |v*(duration N-meanSum (reference K) r)-m| ≤ C*√(m:ℝ) ∧
    j ≤ r ∧ (∀ i < r, 0 < d i) ∧ (d r)⁻¹ = v ∧
    (∀ i < r, reference K i-d i = z (i+1)-z i) ∧
    z 0 = 0 ∧ z j = L N/2 ∧ z r = 0 ∧
    (∀ i < j, ((d i)⁻¹-(1/log 3+ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ∈ Ico j r, ((d i)⁻¹-(v-ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ≤ r, R < z i → (3/2+ξ)*K ≤ (i:ℝ) ∧ z i ≤ R+log i/2) ∧
    Antitone d ∧ (∀ i, 1 ≤ v*d i) ∧ (∀ i, d i ≤ 4) ∧
    exp (bendPrice cost ε N) ≤ weightIntegral d (paths d r (Set.Icc H (2*H)))

def Unmarked (v cost : ℝ) : Prop :=
  ∃ (B C δ W c : ℝ) (H : ℕ → ℝ),
    0 < B ∧ 0 ≤ C ∧ 0 < δ ∧ log 3 ≤ W ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∃ ξ R : ℝ, 0 < ξ ∧ ξ ≤ 1/10 ∧
    ∀ᶠ N : ℕ in atTop, ∃ U : Tiles, c*√(T N) ≤ U.card ∧
      ∀ n ∈ U, bendEvent N n v B C δ W (H N) cost ε ξ R

theorem unmarkedSchedules {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (h : Unmarked v cost) : Schedules v cost := by
  obtain ⟨B,C,δ,W,c,H,pb,hc,pd,pw,pc,lim,work⟩ := h
  refine ⟨B,C,δ,W,c,H,pb,hc,pd,pw,pc,lim,?_⟩
  intro ε he
  obtain ⟨ξ,R,px,sx,big⟩ := work ε he
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pm : 0 < visitLoss v (1/8) := by
    apply mul_pos (Tangent.firstPos (by norm_num : (0:ℝ) < 1/8))
    unfold inflation Occupation.price
    positivity
  refine ⟨ξ,R,visitLoss v (1/8),px,sx,pm,?_⟩
  filter_upwards [big,lim.eventually (eventually_ge_atTop 1)] with N a ph
  obtain ⟨U,card,ok⟩ := a
  refine ⟨U,card,?_⟩
  intro n hn
  obtain ⟨K,r,m,j,d,z,pr,pk,bend,e,nT,nH,mH,round,center,jr,hd,last,step,
    init,peak,zero,early,late,supp,anti,lo,up,mass⟩ := ok n hn
  refine ⟨K,r,m,j,d,z,_,pk,bend,e,nT,nH,mH,round,center,jr,hd,last,step,init,peak,
    zero,early,late,supp,pathsMeas measurableSet_Icc,?_,fixedVisits hv anti lo up pr last ph,mass⟩
  exact fun _ hx => ⟨hx.1,hx.2.2⟩

theorem unmarkedLower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Unmarked v cost) :
    Lower (TripleCount.price (leadingCost v) cost (polynomial v)) L :=
  scheduleLower hv eq (unmarkedSchedules hv h)

theorem unmarkedPower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Unmarked v cost)
    (u : Upper (TripleCount.price (leadingCost v) cost (polynomial v)) L) :
    Band exceptions (fun N => log N - TripleCount.price (leadingCost v) cost (polynomial v) N) L :=
  schedulePower hv eq (unmarkedSchedules hv h) u
end
end TripleCount
#print axioms TripleCount.unmarkedLower
#print axioms TripleCount.unmarkedPower
