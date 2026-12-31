import TripleAiryEdges
namespace TripleCount
open Real TripleEntropy AiryODE
noncomputable section
variable {v H D t : ℝ} {K n : ℕ}

def edgeLoss (v D : ℝ) := 4*curveIntegral v + 2*curvePrice v (3/2) + 2*D

lemma indexCeiling (pc : 0 < centre v) (h : near v t K) (time : t ≤ H^3) (ph : 1 ≤ H) :
    (K:ℝ) ≤ centre v * H^3 + 4*H^2 := by
  have z : √t ≤ H^2 := sqrt_le_iff.mpr ⟨sq_nonneg _,by
    have a := mul_le_mul_of_nonneg_left ph (pow_nonneg (by linarith : 0 ≤ H) 3)
    linarith⟩
  linarith only [h.2,z,mul_le_mul_of_nonneg_left time pc.le]

theorem airySumPrice (hv : v ∈ Set.Ioo (1/log 3) 1) (eq : equation v = 0)
    (pk : 0 < K) (ph : 1 ≤ H) (pd : 0 ≤ D) (time : t ≤ H^3) (h : near v t K)
    (r : straightEnd K + n = bendIndex v K) (len : (n:ℝ) ≤ 2*H^3)
    {s b : ℕ → ℝ} (cell : ∀ i, straightEnd K ≤ i → i < bendIndex v K →
      ∀ x ∈ Set.Icc (node K i) (node K (i+1)),
        AiryODE.energy ((s i)^2) (b i) ≤ curvePrice v x + D/H) :
    Bend.costSum s b (straightEnd K) n / H^2 ≤ airyCost v*H + edgeLoss v D := by
  have pc := (centreRange hv eq).2.1
  have g := gp0
  have vp : 0 < v := lt_trans (by positivity : 0 < 1/log 3) hv.1
  have j : 3/2 < TripleEntropy.join v := (join_range vp eq).1
  have nn : 0 ≤ curveIntegral v := intervalIntegral.integral_nonneg j.le (fun x _ => curveNN v x)
  let f := fun i => AiryODE.energy ((s i)^2) (b i)
  have w := sumCells (curveCont pc) pk (straightEnd K) n f (D/H)
    (fun i il iu => cell i il (by omega))
  rw [r] at w
  have hp : 0 < H := by linarith
  have l : (n:ℝ)*(D/H) ≤ 2*D*H^2 := by
    rw [←mul_div_assoc,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right len pd]
  have a := mul_le_mul_of_nonneg_right (indexCeiling pc h time ph) nn
  have p := mul_le_mul_of_nonneg_right (one_le_pow₀ ph (n:=2)) (curveNN v (3/2))
  rw [div_le_iff₀ (by positivity : 0 < H^2),airyCost,edgeLoss,Bend.costSum]
  unfold f at w
  linarith only [w,l,a,p,edgeCells hv eq pk]
end
end TripleCount
#print axioms TripleCount.indexCeiling
#print axioms TripleCount.airySumPrice
