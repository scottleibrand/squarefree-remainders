import Stef
namespace TripleCap
open Real

/-- A capped state has central length x, two side lengths y, all ≤ W.
The mark density on [0,t] is bounded by 3/(2t). -/
theorem loss (x y W t L : ℝ) (hy : 0 ≤ y) (yx : y ≤ x) (xW : x ≤ W)
    (union : 4*t*L ≤ 6*x*y+3/2*y^2) :
    8*t*L ≤ 5*W*(x+2*y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr xW) (show 0 ≤ x+2*y by linarith),
    mul_nonneg (sub_nonneg.mpr yx) (show 0 ≤ 5*x+3*y by linarith)]

theorem central (x y z : ℝ) (yx : y ≤ x) (xz : x ≤ z) :
    x+2*y ≤ 3*z := by linarith

/-- Uniform for index-dependent holding rates up to the terminal rate. -/
theorem drift (d R U V H Q N : ℝ)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hit : 3/4*(U-V) ≤ H)
    (hr : R ≤ 1148/1000) (hd : 596/1000 ≤ d+1-3*R)
    (chord : Q ≤ 1+15/16*(R-1)*U-H)
    (spread : N ≤ R*(3*V+2/5*U)) :
    Q-1+63/50*(N-(d+1)*V) ≤ 0 := by
  linarith only [hit,chord,spread,mul_le_mul_of_nonneg_right hr hu,
    mul_le_mul_of_nonneg_right hd hv,hu,hv]

/-- If no more than K positions change, a prefix of j positions
has used at least m-(i-j) changes from the full m. -/
theorem seed (g c i j K m used F : ℝ)
    (hc : 0 ≤ c)
    (late : m-used ≤ i-j)
    (tangent : g*j-F ≤ c*(K-(i-j))) :
    g*j-c*used ≤ F+c*(K-m) := by
  linarith only [mul_le_mul_of_nonneg_left late hc,tangent]

theorem payoff (v lam a M : ℝ) (hm : 0 ≤ M)
    (margin : v-lam+3*a ≤ 1/8) :
    (v-lam)*M + a*(3*M) + (2*M-3*M)/8 ≤ 0 := by
  linarith [mul_le_mul_of_nonneg_right margin hm]

end TripleCap
#print axioms TripleCap.loss
#print axioms TripleCap.central
#print axioms TripleCap.drift
#print axioms TripleCap.seed
#print axioms TripleCap.payoff

namespace TripleCap

/-- The zeroth budget has no side children. -/
def next (W : ℕ → ℝ) : ℕ → ℝ
  | 0 => W 0
  | k+1 => W (k+1) + 2 * W k

def complete (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => W
  | n+1 => complete (next W) n

theorem weighted (F G : ℕ → ℝ) (a : ℝ) (K n : ℕ)
    (h : ∀ k ≤ K, F k ≤ a * G k) :
    complete F n K ≤ a * complete G n K := by
  induction n generalizing F G with
  | zero => exact h K le_rfl
  | succ n ih =>
    apply ih
    intro k hk
    cases k with
    | zero => exact h 0 hk
    | succ k =>
      simp only [next]
      linarith [h (k+1) hk, h k (by omega)]

theorem completionStep (W W' E : ℕ → ℝ) (K n : ℕ) (δ : ℝ)
    (central : ∀ k ≤ K, next W k ≤ 3 * W' k)
    (union : ∀ k ≤ K, W' k ≤ next W k)
    (loss : ∀ k ≤ K, next W k - E k ≤ δ * next W k) :
    complete W (n+1) K ≤ 3 * complete W' n K ∧
    complete W' n K ≤ complete W (n+1) K ∧
    complete W (n+1) K - complete E n K ≤ δ * complete W (n+1) K := by
  refine ⟨weighted _ _ _ _ _ central, ?_, ?_⟩
  · simpa [complete] using weighted W' (next W) 1 K n (by simpa using union)
  ·
    have aux (F G : ℕ → ℝ) (m : ℕ) (hyp : ∀ k ≤ K, (1-δ)*F k ≤ G k) :
        (1-δ)*complete F m K ≤ complete G m K := by
      induction m generalizing F G with
      | zero => exact hyp K le_rfl
      | succ m ih =>
        apply ih
        intro k hk
        cases k with
        | zero => exact hyp 0 hk
        | succ k =>
          simp only [next]
          linarith [hyp (k+1) hk,hyp k (by omega)]
    have hh := aux (next W) E n (by intro k hk; linarith [loss k hk])
    rw [complete]
    linarith

end TripleCap
#print axioms TripleCap.completionStep
