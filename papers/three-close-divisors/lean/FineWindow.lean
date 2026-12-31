import FineBend
/-! The price is charged for the actual duration. The factor lost in the
arithmetic transfer will be paid explicitly when we return to integers. -/
namespace TripleCount.Fine
open Real Filter Finset TripleEntropy Occupation
noncomputable section
variable {v : ℝ}

def rate (v : ℝ) (N : ℕ) := leadingCost v * duration N / T N

theorem windows (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0) :
    ∃ E : ℝ, 16 ≤ E ∧
      ∀ᶠ N : ℕ in atTop, ∀ n ∈ counts v (duration N),
        windowMass N n v 2 (width v+2) (1/10) (log 3) (heightScale N)
          (rate v N) (airyCost v) (E/L N) := by
  obtain ⟨E,he,charge,big⟩ := bends hv eq
  have gp := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have pm : 0 < visitLoss v (1/8) := by
    apply mul_pos (Tangent.firstPos (by norm_num : (0:ℝ) < 1/8))
    unfold inflation Occupation.price
    positivity
  refine ⟨E,he,?_⟩
  filter_upwards [big,Tent.apertureBounds hv eq,Tent.wallBudget pm (Tent.slack v),
    heightLimit.eventually (eventually_ge_atTop (1/((1:ℝ)/10))),
    lLimit.eventually (eventually_gt_atTop 0),tLimit.eventually (eventually_gt_atTop 0)]
    with N ok w fac ph pl pt
  have px : 0 < Tent.aperture N / 4 := by have := w.1;positivity
  intro n hn
  obtain ⟨K,r,m,j,d,z,A,pk,bend,e,nT,nH,mH,round,center,jr,pd',last,step,
    init,peak,zero,early,late,supp,ma,good,mark,low⟩ := ok n hn
  obtain ⟨l,u⟩ := abs_le.mp round
  have price : startPrice (rate v N) v (E/L N) N ≤ prefixCost v (duration N) d r (m+1) := by
    have hh : duration N+log (3/2)*K-log 3 ≤ log 3*(r+(m+1):ℕ) := by rw [e];linarith only [l]
    refine le_trans ?_ (priceFloor hv eq pk bend hh d z jr pd' step init peak zero early late)
    rw [startPrice,rate,neg_mul,div_mul_cancel₀ _ pt.ne',div_mul_cancel₀ _ gp.ne']
    linarith only [charge,div_mul_cancel₀ E pl.ne']
  have wall := shiftedWall vp eq pk bend init step px supp
  refine ⟨K,r,m,d,A,_,_,_,pk,bend,e,nT,nH,mH,by linarith only [u],
    pd',last,ma,?_,px,w.2.2.1,wall,pm,fac,mark,price,low⟩
  have pw : log 3 ≤ log 3 := le_rfl
  have pd : 0 < (1:ℝ)/10 := by norm_num
  intro x hx
  obtain ⟨pos,bot,top⟩ := good x hx
  have ident : walk d x r = totalGap x - meanSum (reference K) r := by
    have p := movedHeight init step le_rfl
    rw [zero] at p
    rw [walk,sum_sub_distrib,show (∑ i ∈ range r, gaps x i) = totalGap x from fullTime x,
      sub_eq_zero.mp p,meanSum]
  rw [ident] at bot top
  refine ⟨pos,?_,by linarith only [joinHeight hv eq pk bend,bot,pw]⟩
  have hp : 0 < heightScale N := lt_of_lt_of_le (by positivity) ph
  have sq : heightScale N ≤ √(m:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ pd).mp ph) (sq_nonneg (heightScale N)),
      mH,sq_sqrt (Nat.cast_nonneg m),sqrt_nonneg (m:ℝ)]
  rw [abs_le] at center ⊢
  constructor <;> linarith only [center.1,center.2,mul_le_mul_of_nonneg_left bot vp.le,
    mul_le_mul_of_nonneg_left top vp.le,mul_nonneg vp.le hp.le,
    mul_le_mul_of_nonneg_right hv.2.le hp.le,sq,sqrt_nonneg (m:ℝ)]
end
end TripleCount.Fine
#print axioms TripleCount.Fine.windows
