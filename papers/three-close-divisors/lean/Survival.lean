import Variation
import WalkStep
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace NoGap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- For every input, a sequence of intermediate vectors before and after normalization.
structure ProductBound (T : E →L[ℝ] E) (C : ℝ) where
  n : ℕ
  k : ℕ → ℝ
  c : ℕ → ℝ
  cost : ℕ → ℝ
  path : E → ℕ → E
  G : E → ℕ → ℝ
  initial : ∀ x, path x 0 = x
  final : ∀ x, path x n = T x
  pos : ∀ i < n, 0 ≤ k i
  gpos : ∀ x i, i < n → 0 ≤ G x i
  step : ∀ x i, i < n → (1+k i)*G x i ≤ ‖path x i‖^2 + c i*‖path x i‖^2
  norm : ∀ x i, i < n → ‖path x (i+1)‖^2 = exp (k i)*G x i
  zero : cost 0 = 0
  add : ∀ i < n, cost (i+1) = k i^2+c i+cost i
  limit : exp (cost n) ≤ C^2
  nonneg : 0 ≤ C

theorem productNorm {T : E →L[ℝ] E} {C : ℝ} (s : ProductBound T C) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound s.nonneg
  intro x
  have b (i : ℕ) (hi : i ≤ s.n) : ‖s.path x i‖^2 ≤ exp (s.cost i)*‖x‖^2 := by
    induction i with
    | zero => simp [s.initial,s.zero]
    | succ i ih =>
      rw [s.norm x i hi, s.add i hi, exp_add, mul_assoc]
      exact (normalized (s.pos i hi) (s.gpos x i hi) (sq_nonneg _) (s.step x i hi)).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (exp_pos _).le)
  have h := (b s.n le_rfl).trans (mul_le_mul_of_nonneg_right s.limit (sq_nonneg _))
  rw [s.final, ← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg s.nonneg (norm_nonneg _))

theorem truncation (S : E →L[ℝ] E) (x y u v : E) :
    ⟪x,S y⟫ ≤ ⟪u,S v⟫ +
      (‖x-u‖ * (‖S‖ * ‖y‖) + ‖u‖ * (‖S‖ * ‖y-v‖)) := by
  have a := (real_inner_le_norm (x-u) (S y)).trans
    (mul_le_mul_of_nonneg_left (S.le_opNorm y) (norm_nonneg _))
  have b := (real_inner_le_norm u (S (y-v))).trans
    (mul_le_mul_of_nonneg_left (S.le_opNorm (y-v)) (norm_nonneg _))
  rw [inner_sub_left] at a
  rw [map_sub, inner_sub_right] at b
  linarith

-- The two outside blocks need only lower bounds on the truncated test functions.
theorem outside (S : E →L[ℝ] E) (cone : E → Prop)
    (positive : ∀ x y, cone x → cone y → 0 ≤ ⟪x,S y⟫)
    (u v l r : E) {c : ℝ} (hc : 0 ≤ c)
    (hu : cone u) (hr : cone r) (hl : cone (l-c • u)) (hv : cone (r-c • v)) :
    c^2*⟪u,S v⟫ ≤ ⟪l,S r⟫ := by
  have a := positive _ _ hl hr
  have b := positive _ _ hu hv
  rw [inner_sub_left,real_inner_smul_left] at a
  rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right] at b
  linarith only [a,mul_nonneg hc b]

#print axioms productNorm
#print axioms truncation
#print axioms outside

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

-- I and J are the unscaled interval indicators. l and r include H^(-1/2).
-- T is the normalized full product and S is the normalized middle.
theorem survival {N : ℕ} {P U W : ℕ → ℝ} {a η Q ε B V D : ℝ}
    (s : Chain μ N P U W a η Q ε)
    (hb : 0 ≤ B) (total : W N ≤ V)
    (cap : exp V * (B+ε) ≤ Q) (short : exp (exp V * ε) ≤ 2)
    (sum : N * (exp V * ε) ≤ D)
    (base : 4 * exp (a-B) ≤ η) (start : exp (a-B) * U 0 ≤ P 0)
    {T S : E →L[ℝ] E} {C H L c p : ℝ}
    (full : ProductBound T C) (middle : ProductBound S C)
    (I J x y u v l r : E) (cone : E → Prop)
    (hH : 0 < H) (hL : 0 < L) (hc : 0 < c) (hp : 0 < p)
    (initial : p ≤ P 0) (final : P N = ⟪x,S y⟫)
    (tail : ‖x-u‖ * (C * ‖y‖) + ‖u‖ * (C * ‖y-v‖) ≤ exp (B-B*exp V-D)*p/2)
    (positive : ∀ j k, cone j → cone k → 0 ≤ ⟪j,S k⟫)
    (hu : cone u) (hr : cone r) (hl : cone (l-c • u)) (hv : cone (r-c • v))
    (split : ⟪I,T J⟫ = H*⟪l,S r⟫)
    (size : ‖I‖ * ‖J‖ ≤ H*L) :
    let K := c^2*(exp (B-B*exp V-D)*p/2)
    0 < K ∧ H*K ≤ ⟪I,T J⟫ ∧ ⟪I,T J⟫ ≤ H*L*C ∧ K/L ≤ ‖T‖ ∧ ‖T‖ ≤ C := by
  let K := c^2*(exp (B-B*exp V-D)*p/2)
  have z := (mul_le_mul_of_nonneg_left initial (exp_pos _).le).trans
    (survive s hb total cap short sum base start)
  rw [final] at z
  have bound := productNorm middle
  have loss := (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (norm_nonneg y)) (norm_nonneg (x-u)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bound (norm_nonneg (y-v))) (norm_nonneg u))).trans tail
  have mid : exp (B-B*exp V-D)*p/2 ≤ ⟪u,S v⟫ := by
    linarith only [z,loss,truncation S x y u v]
  have lower : H*K ≤ ⟪I,T J⟫ := by
    rw [split]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left mid (sq_nonneg c)).trans
      (outside S cone positive u v l r hc.le hu hr hl hv)) hH.le
  have top := (real_inner_le_norm I (T J)).trans
    (mul_le_mul_of_nonneg_left (T.le_opNorm J) (norm_nonneg I))
  rw [mul_comm ‖T‖, ← mul_assoc] at top
  have upper := top.trans (mul_le_mul_of_nonneg_right size (norm_nonneg T))
  have normLow : K/L ≤ ‖T‖ := by
    rw [div_le_iff₀ hL, mul_comm]
    apply le_of_mul_le_mul_left _ hH
    rw [← mul_assoc H L]
    exact lower.trans upper
  exact ⟨by positivity,lower,upper.trans (mul_le_mul_of_nonneg_left (productNorm full)
    (mul_nonneg hH.le hL.le)),normLow,productNorm full⟩

#print axioms survival
end NoGap
