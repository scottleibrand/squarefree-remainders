import BendScale
namespace TripleBend
open Real Tangent CapHistory TripleCount Filter
noncomputable section

variable {T v ε : ℝ} {N K M : ℕ}

def laneCost (v T ε : ℝ) (K M : ℕ) :=
  16 + ε*(log T+M) - radial T * (drift v * distance v T K)

lemma exponentBound (h : RootRate v) (t : 1 ≤ T) (b : balanced N T K M)
    (u : radial T*(3*M+CapHistory.slack+1+log 3+startHeight T M) ≤ ε*(log T+M))
    (j : bendIndex v K ≤ N) (hi : ((N-bendIndex v K:ℕ):ℝ) ≤ 2*T) :
    8*↑(N-bendIndex v K)*(radial T)^2 - radial T*|uncapped v T N K M| ≤
      laneCost v T ε K M := by
  have z := zero_lt_one.trans_le t
  have a := mul_le_mul_of_nonneg_left (absDrift h t b j) (radialPos z).le
  have e := mul_le_mul_of_nonneg_right hi (sq_nonneg (radial T))
  unfold laneCost
  linarith only [a,e,u,radialSquare z]

lemma factorBound (t : 0 < T) (z : 1 ≤ log T) {Q : ℕ} (q : T ≤ 50*Q) :
    2/√(Q:ℝ) * (4/soften T) ≤ (512*log T)/√T := by
  have p : 0 < (Q:ℝ) := by linarith
  have c : √T ≤ 8*√(Q:ℝ) := by
    have a := sqrt_nonneg T
    have u := sqrt_nonneg (Q:ℝ)
    nlinarith [sq_sqrt t.le,sq_sqrt p.le]
  have w : 0 < log T := by linarith
  unfold soften
  field_simp
  linarith

lemma envelopeBound (h : RootRate v) (t : 1 ≤ T) (z : 1 ≤ log T)
    (b : balanced N T K M)
    (u : radial T*(3*M+CapHistory.slack+1+log 3+startHeight T M) ≤ ε*(log T+M))
    (j : bendIndex v K ≤ N) (lo : T ≤ 50*↑(N-bendIndex v K))
    (hi : ((N-bendIndex v K:ℕ):ℝ) ≤ 2*T) :
    tiltEnvelope v (soften T) (radial T) T
        (level (rates v K) (startHeight T M) (bendIndex v K)) (N-bendIndex v K)
      ≤ 512*log T/√T * exp (laneCost v T ε K M) := by
  have p : 0 < log T := by linarith
  rw [tiltEnvelope,mul_right_comm]
  exact mul_le_mul (factorBound (zero_lt_one.trans_le t) z lo)
    (exp_le_exp.mpr (exponentBound h t b u j hi)) (exp_pos _).le (by positivity)

end
end TripleBend
#print axioms TripleBend.envelopeBound
