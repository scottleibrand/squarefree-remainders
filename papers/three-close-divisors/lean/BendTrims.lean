import BendFactors
namespace TripleBend
open Real TripleCount TripleEntropy AiryODE MeasureTheory
noncomputable section
variable {v x y : ℝ} {K : ℕ}

def uniformFee (v : ℝ) := down v (3/2)*up (TripleEntropy.join v)
def remainder (v : ℝ) := 2*uniformFee v + endpointCost v

lemma fringe (h : RootRate v) (l : 3/2 ≤ x) (m : x ≤ y) (r : y ≤ TripleEntropy.join v)
    (len : (K:ℝ)*(y-x) ≤ 1) :
    K * (∫ t in x..y, curvePrice v t) ≤ uniformFee v := by
  have u := intervalIntegral.integral_mono_on (μ:=volume) m
    ((curveCont (positiveCentre h)).intervalIntegrable _ _)
    (intervalIntegrable_const (c:=uniformFee v)) (fun t ht => by
      rw [priceProduct h]
      exact mul_le_mul (downAnti h (l.trans ht.1)) (upMono (ht.2.trans r)) (upPos _) (downPos _ _))
  rw [intervalIntegral.integral_const,smul_eq_mul] at u
  have z := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg K)
  rw [←mul_assoc] at z
  exact z.trans (mul_le_of_le_one_left (mul_nonneg (downPos _ _) (upPos _)) len)

lemma remainderNN (h : RootRate v) : 0 ≤ remainder v := by
  have p : 0 ≤ uniformFee v := mul_nonneg (downPos _ _) (upPos _)
  have q : 0 ≤ endpointCost v := sub_nonneg.mpr
    (potentialMono (downAnti h) upMono (downPos _ _) (upPos _) h.cut.1.le)
  unfold remainder;positivity

theorem totalCost (h : RootRate v) (pk : 0 < K) (e : elbow K ≤ bendIndex v K) :
    (K:ℝ) * curveIntegral v ≤ totalAiry v K + remainder v := by
  have m := (nodeMono K e).trans (lastNode h.pos K pk)
  have p : 0 < (K:ℝ) := by positivity
  have l := fringe (K:=K) h le_rfl (elbowLower pk) m (by
    rw [mul_sub,node,mul_div_cancel₀ _ p.ne']; linarith only [(elbowSize K).2])
  have r := fringe (K:=K) h ((elbowLower pk).trans (nodeMono K e)) (lastNode h.pos K pk)
    le_rfl (by
      rw [mul_sub,node,mul_div_cancel₀ _ p.ne']; linarith only [(endSize h K).1])
  have i := (curveCont (positiveCentre h)).intervalIntegrable (μ:=volume)
  rw [curveIntegral,←intervalIntegral.integral_add_adjacent_intervals
    (b:=node K (elbow K)) (i _ _) (i _ _),
    ←intervalIntegral.integral_add_adjacent_intervals (a:=node K (elbow K))
    (b:=node K (bendIndex v K)) (i _ _) (i _ _),remainder]
  linarith only [l,r,sampledCost h pk e]

theorem airyNonneg (h : RootRate v) : 0 ≤ airyCost v :=
  mul_nonneg (positiveCentre h).le (intervalIntegral.integral_nonneg h.cut.1.le
    (fun x _ => curveNN _ x))

def intrinsic (v : ℝ) := airyCost v / root3 (centre v)
lemma intrinsicNN (h : RootRate v) : 0 ≤ intrinsic v :=
  div_nonneg (airyNonneg h) (rootPos (positiveCentre h)).le

theorem exactCost (h : RootRate v) (pk : 0 < K) (e : elbow K ≤ bendIndex v K)
    (l : 1 ≤ height v K) :
    intrinsic v * root3 K ≤ totalAiry v K / height v K ^ 2 + remainder v := by
  have p := zero_lt_one.trans_le l
  have t := positiveCentre h
  have a : (K:ℝ) = (height v K)^3 * centre v := by
    rw [cubeHeight h,div_mul_cancel₀ _ t.ne']
  have b : intrinsic v * root3 K = height v K * (centre v * curveIntegral v) := by
    rw [height,intrinsic,airyCost];ring
  rw [b,←mul_le_mul_iff_left₀ (sq_pos_of_pos p),add_mul,div_mul_cancel₀ _ (by positivity)]
  have j := totalCost h pk e
  linarith only [j,congrArg (fun z => z*curveIntegral v) a,
    le_mul_of_one_le_right (remainderNN h) (one_le_pow₀ l (n:=2))]

end
end TripleBend
#print axioms TripleBend.exactCost
