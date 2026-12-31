import TripleJoinHeight
namespace TripleCount
open MeasureTheory Real Filter Finset TripleEntropy
noncomputable section

/-- The only probability input concerns r gaps through the charged bend.
The centering condition is deterministic. R, M and ξ may depend on ε. -/
def schedule (N n : ℕ) (v B C δ W H cost ε ξ R M : ℝ) :=
  ∃ (K r m j : ℕ) (d z : ℕ → ℝ) (A : Set (Times r)),
    0 < K ∧ r = bendIndex v K ∧ r+(m+1)=n ∧
    (n:ℝ) ≤ B*T N ∧ (n:ℝ) ≤ B*H^3 ∧ δ*H^3 ≤ m ∧
    |log 3*n-(duration N+log (3/2)*K)| ≤ W ∧
    |v*(duration N-meanSum (reference K) r)-m| ≤ C*√(m:ℝ) ∧
    j ≤ r ∧ (∀ i < r, 0 < d i) ∧ (d r)⁻¹ = v ∧
    (∀ i < r, reference K i-d i = z (i+1)-z i) ∧
    z 0 = 0 ∧ z j = L N/2 ∧ z r = 0 ∧
    (∀ i < j, ((d i)⁻¹-(1/log 3+ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ∈ Ico j r, ((d i)⁻¹-(v-ε/2))*(reference K i-d i) ≤ 0) ∧
    (∀ i ≤ r, R < z i → (3/2+ξ)*K ≤ (i:ℝ) ∧ z i ≤ R+log i/2) ∧
    MeasurableSet A ∧
    (∀ x ∈ A, (∀ i, 0 ≤ x i) ∧ H ≤ walk d x r ∧ walk d x r ≤ 2*H) ∧
    (∫ x in A, charged d x * visits d x) ≤ M * weightIntegral d A ∧
    exp (bendPrice cost ε N) ≤ weightIntegral d A

def Schedules (v cost : ℝ) : Prop :=
  ∃ (B C δ W c : ℝ) (H : ℕ → ℝ),
    0 < B ∧ 0 ≤ C ∧ 0 < δ ∧ log 3 ≤ W ∧ 0 < c ∧ Tendsto H atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∃ ξ R M : ℝ, 0 < ξ ∧ ξ ≤ 1/10 ∧ 0 < M ∧
    ∀ᶠ N : ℕ in atTop, ∃ U : Tiles, c*√(T N) ≤ U.card ∧
      ∀ n ∈ U, schedule N n v B C δ W (H N) cost ε ξ R M

theorem scheduleWindow {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Schedules v cost) : WindowBound v (leadingCost v) cost := by
  obtain ⟨B,C,δ,W,c,H,pb,hc,pd,pw,pc,lim,work⟩ := h
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  refine ⟨B,C+2,δ,W,c,H,pb,by linarith,pd,pc,lim,?_⟩
  intro ε he
  obtain ⟨ξ,R,M,px,sx,pm,big⟩ := work ε he
  filter_upwards [big,lim.eventually (eventually_ge_atTop (1/δ)),
    fixedCost (wallFactor ξ R * (2*M)),priceLimit hv eq he W] with N ready ph fac tilt
  obtain ⟨U,card,ok⟩ := ready
  refine ⟨U,card,?_⟩
  intro n hn
  obtain ⟨K,r,m,j,d,z,A,pk,bend,e,nT,nH,mH,round,center,jr,pd',last,step,
    init,peak,zero,early,late,supp,ma,good,mark,low⟩ := ok n hn
  obtain ⟨l,u⟩ := abs_le.mp round
  have price := tilt r j K (m+1) pk bend (by rw [e];linarith only [l])
    d z jr pd' step init peak zero early late
  have wall := shiftedWall vp eq pk bend init step px supp
  refine ⟨K,r,m,d,A,ξ,R,M,pk,bend,e,nT,nH,mH,by linarith only [u],
    pd',last,ma,?_,px,sx,wall,pm,fac,mark,price,low⟩
  intro x hx
  obtain ⟨pos,bot,top⟩ := good x hx
  have ident : walk d x r = totalGap x - meanSum (reference K) r := by
    have p := movedHeight init step le_rfl
    rw [zero] at p
    rw [walk,sum_sub_distrib,show (∑ i ∈ range r, gaps x i) = totalGap x from fullTime x,
      sub_eq_zero.mp p,meanSum]
  rw [ident] at bot top
  refine ⟨pos,?_,by linarith only [joinHeight hv eq pk bend,bot,pw]⟩
  have hp : 0 < H N := lt_of_lt_of_le (by positivity) ph
  have sq : H N ≤ √(m:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pd).mp ph) (sq_nonneg (H N)),
      mH,sq_sqrt (Nat.cast_nonneg m),sqrt_nonneg (m:ℝ)]
  rw [abs_le] at center ⊢
  constructor <;> linarith only [center.1,center.2,mul_le_mul_of_nonneg_left bot vp.le,
    mul_le_mul_of_nonneg_left top vp.le,mul_nonneg vp.le hp.le,
    mul_le_mul_of_nonneg_right hv.2.le hp.le,sq,sqrt_nonneg (m:ℝ)]

theorem scheduleLower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Schedules v cost) :
    Lower (price (leadingCost v) cost (polynomial v)) L :=
  windowLower hv (scheduleWindow hv eq h)

theorem schedulePower {v cost : ℝ} (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (h : Schedules v cost)
    (u : Upper (price (leadingCost v) cost (polynomial v)) L) :
    Band exceptions (fun N => log N - price (leadingCost v) cost (polynomial v) N) L :=
  windowPower hv (scheduleWindow hv eq h) u
end
end TripleCount
#print axioms TripleCount.scheduleLower
#print axioms TripleCount.schedulePower
