import TripleDiscard
namespace TripleCount
open Real Filter Finset MeasureTheory TripleEntropy
noncomputable section

def refund (v : ℝ) := (v - 1/log 3)/2
def polynomial (v : ℝ) := 5/6 - refund v
def startPrice (β v ε : ℝ) (N : ℕ) := -β*T N + (refund v-ε)*L N
def bendPrice (C ε : ℝ) (N : ℕ) := -C*(T N)^((1:ℝ)/3) - (5/6+ε)*L N

/-- One count, before truncating the weighted visit sum. The moment and
height constants may depend on the requested precision. -/
def windowMass (N n : ℕ) (v B C δ W H β cost ε : ℝ) : Prop :=
  ∃ (K r m : ℕ) (d : ℕ → ℝ) (A : Set (Times r)) (ξ R M : ℝ),
    0 < K ∧ r = bendIndex v K ∧ r+(m+1)=n ∧
    (n:ℝ) ≤ B*T N ∧ (n:ℝ) ≤ B*H^3 ∧ δ*H^3 ≤ m ∧
    log 3*n ≤ duration N+log (3/2)*K+W ∧
    (∀ i < r, 0 < d i) ∧ (d r)⁻¹ = v ∧ MeasurableSet A ∧
    (∀ x ∈ A, (∀ i, 0 ≤ x i) ∧ |v*(duration N-totalGap x)-m| ≤ C*√(m:ℝ) ∧
      tangent (hinge v) r K + H - W ≤ totalGap x) ∧
    0 < ξ ∧ ξ ≤ 1/10 ∧ (∀ i < r, wallAt ξ R K (i+1) (meanSum d (i+1))) ∧
    0 < M ∧ wallFactor ξ R * (2*M) ≤ (L N)^2/2 ∧
    (∫ x in A, charged d x * visits d x) ≤ M * weightIntegral d A ∧
    startPrice β v ε N ≤ prefixCost v (duration N) d r (m+1) ∧
    exp (bendPrice cost ε N) ≤ weightIntegral d A

theorem oneCount {N n : ℕ} {v B C δ W H β cost ε : ℝ} (hv : 0 < v)
    (hδ : 0 < δ) (hh : 0 < H)
    (h : windowMass N n v B C δ W H β cost ε) {S : ℝ} (ps : 0 < S)
    (card : 2*√((n:ℝ)) ≤ S*exp (ε*L N)) :
    earlyMass N n v B C δ W H
      (exp (-price β cost (polynomial v) N - 3*ε*L N) / S) := by
  obtain ⟨K,r,m,d,A,ξ,R,M,pk,bend,e,nT,nH,mH,round,pd,last,ma,ok,px,sx,wall,
    pm,factor,mark,lt,mass⟩ := h
  have box := centralBox hv (A:=A) (m:=m) (C:=C) (t:=duration N)
    (fun x hx => ⟨(ok x hx).1,(ok x hx).2.1⟩)
  obtain ⟨E,sub,me,visitsBound,half⟩ := discard pm pd ma box mark
  refine ⟨K,r,m,d,E,bend,e,nT,nH,mH,round,pd,last,me,?_,?_⟩
  · intro x hx
    have good := ok x (sub hx)
    have cmp := mul_le_mul_of_nonneg_left (visitsBound x hx)
      (show 0 ≤ wallFactor ξ R by unfold wallFactor;positivity)
    exact ⟨good.1,good.2.1,good.2.2,(wallVisits px sx pk wall x).trans (cmp.trans factor)⟩
  · have p : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) mH
    have cmp : 2*√(m:ℝ) ≤ S*exp (ε*L N) := by
      refine le_trans ?_ card
      gcongr
      omega
    have id : exp (-price β cost (polynomial v) N - 3*ε*L N) * exp (ε*L N) =
        exp (startPrice β v ε N) * exp (bendPrice cost ε N) := by
      rw [←exp_add,←exp_add]
      unfold price startPrice bendPrice polynomial
      congr 1
      ring
    have a := (div_le_div_of_nonneg_right mass (by norm_num : (0:ℝ) ≤ 2)).trans half
    have c := mul_le_mul (exp_le_exp.mpr lt) a (by positivity) (exp_pos _).le
    rw [div_le_div_iff₀ ps (sqrt_pos.mpr p)]
    linarith only [mul_le_mul_of_nonneg_left cmp
      (exp_pos (-price β cost (polynomial v) N - 3*ε*L N)).le,
      mul_le_mul_of_nonneg_right c ps.le,congrArg (S*·) id]
end
end TripleCount
#print axioms TripleCount.oneCount
