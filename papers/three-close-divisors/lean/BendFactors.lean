import BendCorridor
namespace TripleBend
open Real TripleCount TripleEntropy AiryODE
noncomputable section
variable {v : ℝ} {K i : ℕ}

def down (v x : ℝ) := (-AiryODE.z) * root3 ((Shape.slope x / centre v)^2/2)
def up (x : ℝ) := root3 ((1/flatBend x)^2)

lemma downPos (v x : ℝ) : 0 ≤ down v x := by
  unfold down root3
  exact mul_nonneg (neg_nonneg.mpr z_neg.le) (rpow_nonneg (by positivity) _)

lemma upPos (x : ℝ) : 0 ≤ up x := by unfold up root3;positivity

lemma downAnti (h : RootRate v) : Antitone (down v) := by
  intro x y e
  have p := positiveCentre h
  have s := Shape.slopePos y
  apply mul_le_mul_of_nonneg_left _ (neg_nonneg.mpr z_neg.le)
  exact rootMono (by positivity) (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Shape.slopeAnti e) p.le) 2) (by norm_num))

lemma upMono : Monotone up := by
  intro x y e
  exact rootMono (sq_nonneg _) (pow_le_pow_left₀ (one_div_pos.mpr (bendPos x)).le
    (one_div_le_one_div_of_le (bendPos y) (flatAnti e)) 2)

lemma crossPrice (h : RootRate v) (x y : ℝ) :
    AiryODE.energy ((flatBend x)^2) (Shape.slope y/(centre v * (flatBend x)^2)) =
    down v y * up x := by
  have c := positiveCentre h
  have b := bendPos x
  rw [AiryODE.energy,down,up,mul_assoc]
  unfold root3
  rw [←mul_rpow (by positivity) (sq_nonneg _)]
  congr 2
  field_simp

lemma priceProduct (h : RootRate v) (x : ℝ) : curvePrice v x = down v x * up x := by
  have a : 3/2 ≤ max ((3:ℝ)/2) x := le_max_left _ _
  have p : 0 < max ((3:ℝ)/2) x := by linarith
  have t : 0 < max ((3:ℝ)/2) x - 1 := by linarith
  have c := positiveCentre h
  have b := bendPos x
  rw [curvePrice,←crossPrice h]
  congr 1
  simp only [curveFee,Shape.slope,Shape.stop]
  field_simp

def endpointCost (v : ℝ) :=
  let W := potential (down v) up (3/2) (TripleEntropy.join v)
  W (TripleEntropy.join v) - W (3/2)

def totalAiry (v : ℝ) (K : ℕ) :=
  Bend.costSum (Bend.means (rates v K)) (lowerCharge v K) (elbow K) (spanSize v K)

theorem sampledCost (h : RootRate v) (pk : 0 < K) (e : elbow K ≤ bendIndex v K) :
    K * (∫ x in node K (elbow K)..node K (bendIndex v K), curvePrice v x) ≤
      totalAiry v K + endpointCost v := by
  have z : elbow K + spanSize v K = bendIndex v K := Nat.add_sub_of_le e
  have a := productSum (b:=TripleEntropy.join v) pk (curveCont (positiveCentre h)) (downPos v) upPos
    (downAnti h) upMono (priceProduct h) (elbow K) (spanSize v K) (elbowLower pk)
    (by rw [z]; exact lastNode h.pos K pk)
  rw [z] at a
  refine a.trans_eq (congrArg (· + endpointCost v) ?_)
  apply Finset.sum_congr rfl
  intro j hj
  have u := Finset.mem_range.mp hj
  rw [sampledMean v (show elbow K+j < bendIndex v K by omega),lowerCharge,crossPrice h]

end
end TripleBend
#print axioms TripleBend.sampledCost
