import TriplePrefixCosts
namespace TripleCount
open Real Finset Filter TripleEntropy
noncomputable section

lemma fixedCost (M : ℝ) : ∀ᶠ N : ℕ in atTop, M ≤ (L N)^2/2 := by
  filter_upwards [lLimit.eventually (eventually_ge_atTop (2*M)),
    lLimit.eventually (eventually_ge_atTop 1)] with N big one
  nlinarith

lemma tailConstantCost {B H W u : ℝ} {m : ℕ} (b : 0 < B) (p : 0 < H)
    (bound : ((m+1:ℕ):ℝ) ≤ B*H^3) :
    ((m+1:ℕ):ℝ)*exp (W+u+1-H/2) ≤ B*216*exp (W+u+1) := by
  have t : H/6 ≤ exp (H/6) := by linarith [add_one_le_exp (H/6)]
  have z := pow_le_pow_left₀ (show 0 ≤ H/6 by positivity) t 3
  rw [←exp_nat_mul,show ((3:ℕ):ℝ)*(H/6) = H/2 by norm_num;ring] at z
  rw [exp_sub,←mul_div_assoc,div_le_iff₀ (exp_pos _)]
  have cmp : ((m+1:ℕ):ℝ) ≤ B*216*exp (H/2) := by
    linarith only [bound,mul_le_mul_of_nonneg_left z b.le]
  linarith only [mul_le_mul_of_nonneg_right cmp (exp_pos (W+u+1)).le]

/-- Constants are fixed before the size and the number of arrivals are chosen.
The only history-dependent checks are the initial endpoint, nonnegative gaps,
and one capped sum. -/
theorem completion {w v a b p η δ B : ℝ} (hw : 0 < w) (pa : 0 < a) (bg : b < log 3)
    (p0 : 0 < p) (p1 : p < 1) (e : 0 < η) (pd : 0 < δ) (pb : 0 < B)
    (s : TripleEntropy.slope (TripleEntropy.penalty p) = v⁻¹)
    (h0 : 0 ≤ TripleEntropy.penalty p)
    (room : η*B ≤ (1-TripleEntropy.penalty p)*log (3/2))
    (small : η*B ≤ 1/2) (D W : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℝ, 0 < H → ∀ r m n K : ℕ, ∀ h : r+(m+1)=n,
    (n:ℝ) ≤ B*T N → (n:ℝ) ≤ B*H^3 → δ*H^3 ≤ m →
    r ≤ 2*K → (K:ℝ) ≤ r*p+1 → log 3*n ≤ duration N+log (3/2)*K+W →
    ∀ x : Times r, (∀ i, 0 ≤ x i) → tangent p r K + H - W ≤ totalGap x →
    clockSum x (overlapTerm K) ≤ (L N)^2/2 →
    accepts h N w v a b (p*η/2) H D x := by
  filter_upwards [allowance B w,
    fixedCost ((B/δ)/a * exp D + geoCost D a),
    fixedCost (geoCost (W+1+D) (log 3-b)),
    fixedCost (B*216*exp (W+v⁻¹+1))] with N al size fan tail
  intro H q r m n K h nT nH mH rk cut round x pos high cap y finish above rev
  have py : ∀ i, 0 ≤ y i := finish.1
  have all : ∀ i, 0 ≤ join h x y i := by
    apply (splitSign (beginCut h) _).mpr
    simpa only [join,MeasurableEquiv.apply_symm_apply] using And.intro pos py
  have mn : ((m+1:ℕ):ℝ) ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
  have rn : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  have ratio : (r:ℝ) ≤ B/δ*((m+1:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pd]
    push_cast
    linarith only [mul_le_mul_of_nonneg_right (rn.trans nH) pd.le,
      mul_le_mul_of_nonneg_left mH pb.le,pb]
  obtain ⟨ms,mf⟩ := reverseCosts h pa bg round x y finish rev
  have sz := sizePrefix x y pos finish (rev _ le_rfl).1 pa (div_pos pb pd) ratio
  have f := fanPrefix rk x
  have u := mul_le_mul_of_nonneg_left nH e.le
  have t := mul_le_mul_of_nonneg_right room (pow_pos q 3).le
  have z := mul_le_mul_of_nonneg_right small (pow_pos q 3).le
  have mc := forwardCost h p0 p1 e q cut h0 (by linarith only [u,t])
    (by linarith only [u,z]) s x y py high above
  refine totals (K:=K) hw (al n nT) _ all ?_ ?_ ?_
  · linarith only [ms,sz,size,sq_nonneg (L N)]
  · linarith only [mf,f,fan,cap]
  · have c := tailConstantCost (W:=W) (u:=v⁻¹) pb q (mn.trans nH)
    linarith only [mc,c,cap,tail]
end
end TripleCount
#print axioms TripleCount.completion
