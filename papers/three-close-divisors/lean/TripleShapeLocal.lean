import TripleShapeTurn
namespace TripleCount.Shape
open Real TripleEntropy AiryODE
noncomputable section
variable {v H x : ℝ} {K i : ℕ}

lemma kSmall (c : Regime v H K) : 1/(K:ℝ) ≤ 1/H := by
  have q := c.ph
  exact one_div_le_one_div_of_le (by linarith : 0 < H) (by nlinarith [c.many])

lemma slopeRatio (c : Regime v H K) (hx : x ∈ Set.Icc (node K i) (node K (i+1)))
    (up : x ≤ 2) : slope (node K i) ≤ (1+8/H) * slope x := by
  let a := stop (node K i)
  let b := stop x
  have l : 3/2 ≤ a := ends _
  have h : a ≤ b := ord hx.1
  have u : b ≤ 2 := max_le (by norm_num) up
  have ph : 0 < H := by linarith [c.ph]
  have step : b-a ≤ 1/H := by
    refine (size hx.1).trans (le_trans ?_ (kSmall c))
    linarith only [hx.2,next K i]
  have d : b*(b-1) - a*(a-1) ≤ 4/H := by
    have q := mul_le_mul_of_nonneg_right (show b+a-1 ≤ 4 by linarith) (sub_nonneg.mpr h)
    linarith only [q,step,show (4:ℝ)/H = 4*(1/H) by ring]
  have low : (1:ℝ)/2 ≤ a*(a-1) := by nlinarith
  change 1/(a*(a-1)) ≤ (1+8/H)*(1/(b*(b-1)))
  rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by linarith) (by nlinarith)]
  linarith only [d,show (8:ℝ)/H = 2*(4/H) by ring,mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ 8/H)]

lemma meanRatio (c : Regime v H K) (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (hi : i+1 < bendIndex v K)
    (hx : node K i ≤ x) :
    flatBend x ≤ (1+4/H)*baseline v K (i+1) := by
  have p : 0 < H := by linarith [c.ph]
  have k : (0:ℝ) < K := by exact_mod_cast c.pk
  have a := fall (nodeMono K (show i ≤ i+1+1 by omega))
  rw [next K (i+1),next K i] at a
  have a' : flatBend (node K i) - flatBend (node K (i+1+1)) ≤ 4/H := by
    rw [next K (i+1),next K i]
    linarith only [a,kSmall c,show (4:ℝ)/H = 4*(1/H) by ring,mul_le_mul_of_nonneg_right (slopeUp (node K i))
      (by positivity : (0:ℝ) ≤ 1/K)]
  have r := (meanEdges c.pk (i+1)).1
  have b := mul_le_mul_of_nonneg_left (baseBox hv c.pk (i+1)).1
    (by positivity : (0:ℝ) ≤ 4/H)
  have e : baseline v K (i+1) = reference K (i+1) := by
    simp only [baseline,hi,↓reduceIte,baseBefore hv eq c.pk hi]
  rw [←e] at r
  linarith only [a',r,b,bendAnti hx]

lemma closeRatio (hv : v ∈ Set.Ioo (1/log 3) 1) (c : Regime v H K)
    {s : ℝ} (hs : |s-baseline v K i| ≤ 1/H) :
    s ≤ (1+1/H)*baseline v K i := by
  have p : 0 < H := by linarith [c.ph]
  linarith only [(abs_le.mp hs).2,mul_le_mul_of_nonneg_left (baseBox hv c.pk i).1
    (by positivity : (0:ℝ) ≤ 1/H)]
end
end TripleCount.Shape
#print axioms TripleCount.Shape.slopeRatio
#print axioms TripleCount.Shape.meanRatio
