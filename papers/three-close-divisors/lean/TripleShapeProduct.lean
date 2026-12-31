import TripleShapeLocal
namespace TripleCount.Shape
open Real TripleEntropy AiryODE
noncomputable section
variable {v H s x : ℝ} {K i : ℕ}

def inflate (H : ℝ) := (1+1/H)*(1+8/H)*(1+1/H)^3*(1+3/H)*(1+4/H)

theorem compareProduct (c : Regime v H K) (hv : v ∈ Set.Ioo (1/log 3) 1)
    (eq : equation v = 0) (hi : i+1 < bendIndex v K) (ps : 0 < s)
    (hs : |s-baseline v K i| ≤ 1/H)
    (hx : x ∈ Set.Icc (node K i) (node K (i+1))) :
    s * offer v H K i ≤ inflate H * (slope x / (centre v * flatBend x)) := by
  have h : 0 < H := by linarith [c.ph]
  have p := c.pc
  have k : (0:ℝ) < K := by exact_mod_cast c.pk
  have a : 0 < baseline v K i := zero_lt_one.trans_le (baseBox hv c.pk _).1
  have b : 0 < baseline v K (i+1) := zero_lt_one.trans_le (baseBox hv c.pk _).1
  have f := bendPos x
  have g := slopePos x
  have step := slopeRatio c hx (hx.2.trans (belowTwo hv c.pk hi.le))
  have near := closeRatio hv c hs
  have z : last v K i = 1 := by simp [last,hi]
  have m := meanRatio c hv eq hi hx.1
  have q : 1 / baseline v K (i+1) ≤ (1+4/H)/flatBend x := by
    rw [div_le_div_iff₀ b f,one_mul];exact m
  have w := mul_le_mul near step (slopePos _).le (by positivity)
  have d := mul_le_mul c.high q (by positivity) (by positivity)
  have y := mul_le_mul w d (by positivity) (by positivity)
  have j := mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ (1+1/H)^3 / baseline v K i)
  unfold offer coef mult inflate
  rw [z]
  convert j using 1 <;> field_simp

lemma factorBound {H : ℝ} (hh : 1 ≤ H) :
    1 ≤ inflate H ∧ inflate H ≤ 1 + 2879/H := by
  have p : 0 < H := by linarith
  have pos : 0 ≤ 1/H := by positivity
  have small : 1/H ≤ 1 := div_le_self zero_le_one hh
  have step {a b f : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
      (u : f ≤ 1+a/H) : f * (1+b/H) ≤ 1+(a+b+a*b)/H := by
    refine le_trans (mul_le_mul_of_nonneg_right u (by positivity)) ?_
    have w := mul_le_mul_of_nonneg_left small
      (by positivity : 0 ≤ a*b*(1/H))
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [w]
  unfold inflate
  constructor
  · have m (a : ℝ) (q : 0 ≤ a) : 1 ≤ 1+a/H := le_add_of_nonneg_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (m 1 zero_le_one) (m 8 (by norm_num))) (one_le_pow₀ (m 1 zero_le_one)))
      (m 3 (by norm_num))) (m 4 (by norm_num))
  · have u := step (a:=1) (b:=8) (by norm_num) (by norm_num) (le_refl _)
    have v := step (b:=1) (by norm_num) (by norm_num) u
    have w := step (b:=1) (by norm_num) (by norm_num) v
    have t := step (b:=1) (by norm_num) (by norm_num) w
    have y := step (b:=3) (by norm_num) (by norm_num) t
    have r := step (b:=4) (by norm_num) (by norm_num) y
    norm_num at r
    convert r using 1
    ring
end
end TripleCount.Shape
#print axioms TripleCount.Shape.compareProduct
#print axioms TripleCount.Shape.factorBound
