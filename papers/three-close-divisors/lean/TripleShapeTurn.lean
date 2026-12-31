import TripleShapeBox
namespace TripleCount.Shape
open Real TripleEntropy AiryODE Finset
noncomputable section
variable {v H : ℝ} {K i : ℕ}

theorem productVariation {F G : ℕ → ℝ} {A B : ℝ} (pa : 0 ≤ A) (pb : 0 ≤ B)
    (f : Antitone F) (g : Monotone G) (x : ∀ i, F i ∈ Set.Icc 0 A)
    (y : ∀ i, G i ∈ Set.Icc 0 B) (m n : ℕ) :
    (∑ k ∈ range n, |F (m+(k+1))*G (m+(k+1)) - F (m+k)*G (m+k)|) ≤ 2*A*B := by
  have aux (i : ℕ) :
      |F (i+1)*G (i+1)-F i*G i| ≤
      B*(F i-F (i+1)) + A*(G (i+1)-G i) := by
    have h := sub_nonneg.mpr (f (Nat.le_succ i))
    have p := sub_nonneg.mpr (g (Nat.le_succ i))
    rw [abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right (y i).2 h,
        mul_nonneg (x (i+1)).1 p,mul_nonneg pa p]
    · linarith only [mul_le_mul_of_nonneg_right (x (i+1)).2 p,
        mul_nonneg (y i).1 h,mul_nonneg pb h]
  refine le_trans (sum_le_sum (fun i _ => aux (m+i))) ?_
  have s := sum_range_sub (fun k => -F (m+k)) n
  simp only [neg_sub_neg,add_zero,Nat.add_succ] at s
  have z := sum_range_sub (fun k => G (m+k)) n
  simp only [add_zero,Nat.add_succ] at z
  simp only [sum_add_distrib,←mul_sum,s,z,Nat.add_succ]
  linarith only [mul_le_mul_of_nonneg_left (x m).2 pb,mul_le_mul_of_nonneg_left (y (m+n)).2 pa,
    mul_nonneg pb (x (m+n)).1,mul_nonneg pa (y m).1]

lemma rtMono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : root3 x ≤ root3 y :=
  Real.rpow_le_rpow hx h (by positivity)
lemma rtNN {x : ℝ} (h : 0 ≤ x) : 0 ≤ root3 x := Real.rpow_nonneg h _
def variation (v : ℝ) := 2*root3 2*root3 (128/centre v)
lemma variationNN (pc : 0 < centre v) : 0 ≤ variation v :=
  mul_nonneg (mul_nonneg (by norm_num) (rtNN (by norm_num))) (rtNN (by positivity))

theorem turnBound (hv : v ∈ Set.Ioo (1/log 3) 1) (c : Regime v H K)
    {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ s i) (a : Antitone s) (m n : ℕ) :
    Bend.turn s (offer v H K) m n ≤ variation v := by
  let F := fun i => root3 (slope (node K i))
  let G := fun i => AiryODE.dilation ((s i)^2) (coef v H K i)
  have p := c.pc
  have ph : 0 < H := by linarith [c.ph]
  have pos (i) : 0 < coef v H K i := lt_of_lt_of_le (by norm_num) (c.ratio hv i).1
  have ps (i) : 0 < s i := zero_lt_one.trans_le (hs i)
  have e (i) : AiryODE.dilation ((s i)^2) (offer v H K i) = F i * G i := by
    unfold F G AiryODE.dilation root3 offer
    rw [show 2*(slope (node K i)*coef v H K i)/s i^2 =
      slope (node K i)*(2*coef v H K i/s i^2) by ring]
    exact Real.mul_rpow (slopePos _).le
      (div_nonneg (mul_nonneg (by norm_num) (pos _).le) (sq_nonneg _))
  unfold Bend.turn
  simp_rw [e]
  refine productVariation (rtNN (by norm_num)) (rtNN (by positivity)) ?_ ?_ ?_ ?_ _ _
  · exact fun i j h => rtMono (slopePos _).le (slopeAnti (nodeMono K h))
  · intro i j h
    exact dilation_mono (pow_pos (ps _) _) (pow_le_pow_left₀ (ps _).le (a h) _)
      (pos _) (coefMono hv c.pk ph h)
  · exact fun i => ⟨rtNN (slopePos _).le,rtMono (slopePos _).le (slopeUp _)⟩
  · intro i
    refine ⟨(dilation_pos (pow_pos (ps i) _) (pos i)).le,?_⟩
    have r := dilation_mono (by norm_num : (0:ℝ)<1) (one_le_pow₀ (hs i) (n:=2))
      (pos i) (c.ratio hv i).2
    exact r.trans (by unfold AiryODE.dilation;rw [div_one, show 2*(64/centre v) = 128/centre v by ring])
end
end TripleCount.Shape
#print axioms TripleCount.Shape.productVariation
#print axioms TripleCount.Shape.turnBound
