import TripleHinge
namespace TripleCount
open Real Filter Finset MeasureTheory TripleEntropy
noncomputable section

/-- One initial walk through the bend. No future path, window width, mark
distribution, or terminal probability is part of this input. -/
def earlyMass (N n : ℕ) (v B C δ W H z : ℝ) :=
  ∃ (K r m : ℕ) (d : ℕ → ℝ) (A : Set (Times r)),
    r = bendIndex v K ∧ r+(m+1)=n ∧
    (n:ℝ) ≤ B*T N ∧ (n:ℝ) ≤ B*H^3 ∧ δ*H^3 ≤ m ∧
    log 3*n ≤ duration N+log (3/2)*K+W ∧
    (∀ i < r, 0 < d i) ∧ (d r)⁻¹ = v ∧ MeasurableSet A ∧
    (∀ x ∈ A, (∀ i, 0 ≤ x i) ∧ |v*(duration N-totalGap x)-m| ≤ C*√(m:ℝ) ∧
      tangent (hinge v) r K + H - W ≤ totalGap x ∧
      clockSum x (overlapTerm K) ≤ (L N)^2/2) ∧
    z ≤ exp (prefixCost v (duration N) d r (m+1)) * weightIntegral d A / √(m:ℝ)

def Early (cost s : ℕ → ℝ) : Prop :=
  ∃ (v B C δ W : ℝ) (H : ℕ → ℝ),
    v ∈ Set.Ioo (1/log 3) 1 ∧ 0 < B ∧ 0 ≤ C ∧ 0 < δ ∧ Tendsto H atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ (U : Tiles) (z : ℕ → ℝ),
      (∀ n ∈ U, earlyMass N n v B C δ W (H N) (z n)) ∧
      exp (-cost N - ε*s N) ≤ ∑ n ∈ U, z n

theorem toPrefix {cost s : ℕ → ℝ} (h : Early cost s) : PrefixLower cost s := by
  obtain ⟨v,B,C,δ,W,H,hv,pb,hc,pd,lim,early⟩ := h
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  obtain ⟨p0,p1,sl,lo,η,e,room,small⟩ := chooseCurve hv pb
  let a := v⁻¹/2
  let b := (v⁻¹+log 3)/2
  have pa : 0 < a := by unfold a;positivity
  have pp : 0 < b := by unfold b;positivity
  have lt : 1 < v*log 3 := (div_lt_iff₀ g).mp hv.1
  have short : v*a < 1 := by unfold a; field_simp; norm_num
  have long : 1 < v*b := by unfold b;linarith only [lt,mul_inv_cancel₀ vp.ne']
  have bg : b < log 3 := by
    unfold b
    have q : v⁻¹ < log 3 := by rw [←one_div,div_lt_iff₀ vp,mul_comm];exact lt
    linarith
  intro w hw
  refine ⟨v,a,b,hinge v*η/2,C,δ,H,vp,pa,pp,short,long,by positivity,hc,pd,lim,?_⟩
  intro D _ ε he
  filter_upwards [early ε he,lim.eventually (eventually_gt_atTop 0),
    completion hw pa bg p0 p1 e pd pb sl lo room small D W] with N hn ph good
  obtain ⟨U,z,aU,low⟩ := hn
  refine ⟨U,z,?_,low⟩
  intro n hN
  obtain ⟨K,r,m,d,A,bend,h,nT,nH,mH,round,pd',last,ma,ok,price⟩ := aU n hN
  have cut := bendRound hv K
  rw [←bend] at cut
  refine ⟨r,m,h,d,A,mH,pd',last,ma,?_,price⟩
  intro x hx
  obtain ⟨pos,near,high,cap⟩ := ok x hx
  exact ⟨near,good _ ph r m n K h nT nH mH cut.1 cut.2 round x pos high cap⟩

theorem lowerFromEarly {cost s : ℕ → ℝ} (h : Early cost s)
    (hs : Tendsto s atTop atTop) (scale : ∀ᶠ N in atTop, L N ≤ s N) :
    Lower cost s := fromArrival hs (prefixArrival (toPrefix h) scale)

theorem earlyPower {β C p : ℝ} (h : Early (price β C p) L)
    (u : Upper (price β C p) L) : Band exceptions (fun N => log N - price β C p N) L :=
  prefixPower (toPrefix h) u
end
end TripleCount
#print axioms TripleCount.lowerFromEarly
#print axioms TripleCount.earlyPower
