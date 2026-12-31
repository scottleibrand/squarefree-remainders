import TripleJoin
namespace TripleCount
open MeasureTheory Real Finset Filter
noncomputable section

/-- All conditions that the early path must guarantee for *every* permitted
completion. The tail length is m+1. Its target depends on the prefix. -/
def accepts {n r m : ℕ} (h : r+(m+1)=n) (N : ℕ) (w v a b ρ H D : ℝ)
    (x : Times r) :=
  ∀ y ∈ finishSet (m+1) (duration N-totalGap x),
    (∀ i ≤ m, curve v⁻¹ ρ H i ≤ partialTime y i) →
    (∀ i, ∀ hi : i ≤ m+1, a*i-D ≤ reverseSum y hi ∧ reverseSum y hi ≤ b*i+D) →
    Track N w (arrivals (start N) (join h x y))

def prefixInput (N n : ℕ) (w v a b ρ C δ H D z : ℝ) :=
  ∃ (r m : ℕ) (h : r+(m+1)=n) (d : ℕ → ℝ) (A : Set (Times r)),
    δ*H^3 ≤ m ∧ (∀ i < r, 0 < d i) ∧ (d r)⁻¹ = v ∧ MeasurableSet A ∧
    (∀ x ∈ A, |v*(duration N-totalGap x)-m| ≤ C*√(m:ℝ) ∧ accepts h N w v a b ρ H D x) ∧
    z ≤ exp (prefixCost v (duration N) d r (m+1)) * weightIntegral d A / √(m:ℝ)

theorem prefixGain {v a b ρ C δ : ℝ} (hv : 0 < v) (pa : 0 < a) (pb : 0 < b)
    (short : v*a < 1) (long : 1 < v*b) (curv : 0 < ρ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ c > (0:ℝ), ∃ D > (0:ℝ), ∀ᶠ H in atTop,
      ∀ N n w z, prefixInput N n w v a b ρ C δ H D z →
      z*c ≤ exp (-duration N) * pathVolume N w n := by
  obtain ⟨c,pc,D,pD,u⟩ := terminalBridge hv pa pb short long curv hc hd
  refine ⟨c,pc,D,pD,?_⟩
  filter_upwards [u,eventually_gt_atTop 0] with H endpt ph
  rintro N n w z ⟨r,m,h,d,A,hm,pd,last,ha,good,hz⟩
  have pm : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  refine (mul_le_mul_of_nonneg_right hz pc.le).trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine spliceMass hv pd last h ha (by positivity) ?_
  intro x hx
  obtain ⟨near,admitTail⟩ := good x hx
  obtain ⟨E,me,fin,above,rev,low⟩ := endpt m hm _ near
  exact ⟨E,me,fin,fun y hy => admitTail y (fin hy) (above y hy) (rev y hy),
    (div_le_iff₀ (sqrt_pos.mpr pm)).mpr low⟩

/-- A deterministic continuation test and a weighted estimate on prefixes alone.
The endpoint constant and shortening the clock are absorbed at precision L. -/
def PrefixLower (cost s : ℕ → ℝ) : Prop :=
  ∀ w : ℝ, 0 < w → ∃ (v a b ρ C δ : ℝ) (H : ℕ → ℝ),
    0 < v ∧ 0 < a ∧ 0 < b ∧ v*a < 1 ∧ 1 < v*b ∧ 0 < ρ ∧ 0 ≤ C ∧ 0 < δ ∧
    Tendsto H atTop atTop ∧
    ∀ D : ℝ, 0 < D → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ (U : Tiles) (z : ℕ → ℝ),
      (∀ n ∈ U, prefixInput N n w v a b ρ C δ (H N) D (z n)) ∧
      exp (-cost N - ε*s N) ≤ ∑ n ∈ U, z n

theorem prefixArrival {cost s : ℕ → ℝ} (h : PrefixLower cost s)
    (scale : ∀ᶠ N in atTop, L N ≤ s N) : Arrival cost s := by
  intro w hw ε he
  obtain ⟨v,a,b,ρ,C,δ,H,hv,pa,pb,short,long,curv,hc,hd,lim,pre⟩ := h w hw
  obtain ⟨c,pc,D,pD,u⟩ := prefixGain hv pa pb short long curv hc hd
  have q : 0 < ε/4 := by positivity
  filter_upwards [lim.eventually u,pre D pD _ (half_pos he),scale,startCost q,
    lLimit.eventually (eventually_ge_atTop (-log c / (ε/4))),
    logLimit.eventually (eventually_gt_atTop 0)] with N gain hu ho hs hl hn
  obtain ⟨U,z,ok,low⟩ := hu
  refine ⟨U,?_⟩
  have bound := sum_le_sum (fun n h' => gain N n w (z n) (ok n h'))
  rw [←mul_sum,←sum_mul] at bound
  apply le_of_mul_le_mul_left _ (exp_pos (-duration N))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right low pc.le).trans bound)
  rw [←exp_log hn,←exp_add,←exp_add,←exp_log pc,←exp_add,exp_le_exp]
  unfold duration T
  linarith [(div_le_iff₀ q).mp hl,mul_le_mul_of_nonneg_left ho he.le]

theorem prefixPower {β C p : ℝ} (h : PrefixLower (price β C p) L)
    (u : Upper (price β C p) L) : Band exceptions (fun N => log N - price β C p N) L :=
  arrivalPower (prefixArrival h (Eventually.of_forall fun _ => le_rfl)) u
end
end TripleCount
#print axioms TripleCount.prefixGain
#print axioms TripleCount.prefixArrival
#print axioms TripleCount.prefixPower
