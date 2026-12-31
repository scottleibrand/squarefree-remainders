import CapHit
namespace CapHistory
open MeasureTheory Real Set PowerGate AiryClock
noncomputable section

lemma earlierWork (w : ℝ) (hw : 0 < w) (k : ℕ) {i j : ℕ} (l : i ≤ j) (h : Hist) :
    allWork w k i (dropH (j-i) h) ≤ allWork w k j h := by
  induction l generalizing h with
  | refl => simp
  | @step j hij ih =>
    rw [allWork]
    apply le_trans _ (le_add_of_nonneg_right ((rankPay w hw k j).nn _))
    have q := ih (dropH 1 h)
    rw [dropDrop, Nat.add_comm (j-i) 1, ←Nat.add_sub_assoc hij 1,Nat.add_comm 1 j] at q
    exact q

def allPrice (w R m B : ℝ) (k J N : ℕ) (q : Trace) :=
  scale R B w m * chargeAll w m k J (dropH (N-J) q.2)

lemma allPricePay {w R : ℝ} (hw : 0 < w) (hr : 0 ≤ R) (m B : ℝ) (k J N : ℕ) :
    Pay (allPrice w R m B k J N) :=
  (Pay.const (scaleNN hr B w m)).mul
    ((chargePay w m hw k J).comp ((dropMeas (N-J)).comp measurable_snd))

lemma prefixPrice {w R : ℝ} (hw : 0 < w) (hr : 0 ≤ R) (m B : ℝ) (k J N : ℕ)
    {n i : ℕ} (last : i+n=N) (left : i ≤ J) (cut : J ≤ N)
    {p q : Trace} (hq : back n q=p) :
    scale R B w m * chargeAll w m k i p.2 ≤ allPrice w R m B k J N q := by
  subst p
  apply mul_le_mul_of_nonneg_left _ (scaleNN hr ..)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have z := earlierWork w hw k left (dropH (N-J) q.2)
  rw [dropDrop,show J-i+(N-J)=n by omega] at z
  exact z

variable {v δ : ℝ} (D : Two v δ)

/-- Stop on the first affordable hit. On that branch there is no
recursion to another hit. Its charge is dominated on every continuation
by the same all-trigger payoff. -/
theorem firstCheap (rate : v+2*δ ≤ 9867/10000) (T W w R m B : ℝ)
    (hw : 0 < w) (small : w < W/2) (hr : 0 ≤ R) (k i n : ℕ)
    (last : i+n = D.N) (budget : T+toll*k+3*m ≤ D.N*log 3+B)
    (p : Trace)
    {f : Trace → ℝ} (hf : Pay f) (unit : ∀ q, f q ≤ 1)
    (support : ∀ q, 0 < f q → ends W T D.N q)
    (occurs : ∀ q, back n q=p → 0 < f q →
      ∃ a, i ≤ a ∧ a ≤ D.J ∧ cheap w R k a (back (D.N-a) q)) :
    paths D.plan n i p f ≤ paths D.plan n i p (allPrice w R m B k D.J D.N) := by
  have pg := allPricePay hw hr m B k D.J D.N
  induction n generalizing i p with
  | zero =>
    by_cases pos : 0 < f p
    · obtain ⟨a,l,h,_⟩ := occurs p (backZero _) pos
      have r := D.early
      omega
    exact (le_of_not_gt pos).trans (pg.nn p)
  | succ n ih =>
    by_cases z : i ≤ D.J ∧ cheap w R k i p
    · apply (afterHit D rate T W w R m B hw small hr k i (n+1) last budget p z.2 hf unit support).trans
      let b := scale R B w m * chargeAll w m k i p.2
      have nn : 0 ≤ b := mul_nonneg (scaleNN hr ..) ((chargePay w m hw k i).nn _)
      have a := pathsMono D.plan (n+1) i p (Pay.const nn) pg
        (fun _ h _ _ => prefixPrice hw hr m B k _ _ last z.1 D.early.le h)
      rw [pathsConst] at a
      rw [mul_assoc]
      exact a
    rw [peel,peel]
    apply stepMono D.plan i p (pathFn D.plan n (i+1) hf) (pathFn D.plan n (i+1) pg)
    intro s _ y _
    apply ih _ (by omega)
    intro q b h
    have a : back (n+1) q = p := by rw [Nat.add_comm n 1,←backBack,b,backAdvance]
    obtain ⟨j,l,r,c⟩ := occurs q a h
    refine ⟨j,?_,r,c⟩
    rcases l.eq_or_lt with e|e
    · subst j
      rw [show D.N-i=n+1 by omega,a] at c
      exact (z ⟨r,c⟩).elim
    exact e

def hitTax (w m : ℝ) (k J N : ℕ) (u : Hist) :=
  let O := wallVisits k m J (dropH (N-J) u)
  1+3 * exp (-m) * coeff w * O + 3/2 * (coeff w * O)^2

lemma taxBound {w : ℝ} (hw : 0 < w) (m : ℝ) (k J N : ℕ) (cut : J ≤ N)
    (span : 6*(J-1) ≤ 11*k) (u h : Hist) :
    avg N u h (fun z => chargeAll w m k J (dropH (N-J) z)) ≤ hitTax w m k J N u := by
  have a := avgDrop J (N-J) u h (chargeAll w m k J)
  rw [Nat.add_sub_of_le cut] at a
  rw [a]
  exact chargeAvg w m hw k J span _ _

end
end CapHistory
#print axioms CapHistory.firstCheap
#print axioms CapHistory.taxBound
