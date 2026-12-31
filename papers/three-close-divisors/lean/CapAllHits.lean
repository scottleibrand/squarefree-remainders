import CapCount
namespace CapHistory
open Real MeasureTheory Finset
noncomputable section

/-- The increment at rank j is the unconditional charge per hit times
the cap count at that rank. No maximizer or tie choice occurs here. -/
def totalFee (w : ℝ) (k : ℕ) : ℕ → Hist → ℝ
  | 0,_ => 1
  | n+1,u => totalFee w k n (dropH 1 u) + count (n+1) k * fee w (u 0)

lemma totalFeeOne (w : ℝ) (hw : 0 < w) (k n : ℕ) (u : Hist) :
    1 ≤ totalFee w k n u := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih => exact (ih _).trans (le_add_of_nonneg_right
      (mul_nonneg (countPos ..).le (feeNN hw _)))

theorem costBound (w : ℝ) (hw : 0 < w) (s : Word) (k d N : ℕ) (cap : d ≤ k)
    (span : 6*N ≤ 11*k) (left : s.length ≤ N)
    (available : d + s.length ≤ changes s + N) (u : Hist) :
    discount k d * costWord w s u ≤ 3 * totalFee w k s.length u := by
  induction s generalizing u with
  | nil =>
    simp only [costWord,List.length_nil,totalFee,mul_one]
    exact (discountLe cap).trans (by norm_num)
  | cons a s ih =>
    have b := prefixBound (a::s) k d N cap span left available
    simp only [List.length_cons,changes] at left available
    have z := ih (by omega) (by split at available <;> omega) (dropH 1 u)
    rw [costWord,List.length_cons,totalFee,mul_add,mul_add,← mul_assoc,← mul_assoc]
    exact add_le_add z (mul_le_mul_of_nonneg_right b (feeNN hw _))

def rankWork (w : ℝ) (k n : ℕ) (h : Hist) :=
  ∑ s ∈ words n k, discount k (changes s) * work w s h

def allWork (w : ℝ) (k : ℕ) : ℕ → Hist → ℝ
  | 0,_ => 0
  | n+1,h => allWork w k n (dropH 1 h) + rankWork w k n h

lemma rankPay (w : ℝ) (hw : 0 < w) (k n : ℕ) : Pay (rankWork w k n) :=
  Pay.sum _ fun s _ => (Pay.const (discountPos k (changes s)).le).mul (workPay w hw s)

lemma allPay (w : ℝ) (hw : 0 < w) (k n : ℕ) : Pay (allWork w k n) := by
  induction n with
  | zero => exact Pay.const le_rfl
  | succ n ih => exact (ih.comp (dropMeas 1)).add (rankPay w hw k n)

lemma rankAvg (w : ℝ) (hw : 0 < w) (k n : ℕ) (span : 6*n ≤ 11*k) (u h : Hist) :
    avg (n+1) u h (rankWork w k n) ≤
      3 * totalFee w k n (dropH 1 u) * (count (n+1) k * fee w (u 0)) := by
  let F := fun s z => discount k (changes s) * work w s z
  have a (s : Word) : Pay (F s) :=
    (Pay.const (discountPos k (changes s)).le).mul (workPay w hw s)
  let L := 3 * totalFee w k n (dropH 1 u)
  have hL : 0 ≤ L := mul_nonneg (by norm_num) (zero_le_one.trans (totalFeeOne w hw k n _))
  have b (s) (hs : s ∈ words n k) : avg (n+1) u h (F s) ≤ L * fee w (u 0) := by
    obtain ⟨len,cap⟩ := validInfo ((exactly ..).mp hs)
    have p := workAvg w hw s u h
    rw [len] at p
    have q := costBound w hw s k (changes s) n cap span len.le (by omega) (dropH 1 u)
    rw [len] at q
    unfold F
    rw [avgMul]
    apply (mul_le_mul_of_nonneg_left p (discountPos ..).le).trans
    rw [mul_left_comm,mul_comm L]
    exact mul_le_mul_of_nonneg_left q (feeNN hw _)
  change avg (n+1) u h (fun z => ∑ s ∈ words n k, F s z) ≤ _
  rw [avgSum _ _ _ _ (fun s _ => a s)]
  apply (sum_le_sum b).trans
  rw [sum_const,nsmul_eq_mul,wordCount,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (countLe k (Nat.le_succ n)) (feeNN hw _)) hL

/-- Sum the cost of every trigger, even if simultaneous or later than
the first. The telescoping square retains the diagonal saving. -/
theorem allAvg (w : ℝ) (hw : 0 < w) (k J : ℕ) (span : 6*(J-1) ≤ 11*k) (u h : Hist) :
    avg J u h (allWork w k J) ≤ 3/2 * ((totalFee w k J u)^2-1) := by
  induction J generalizing u with
  | zero => norm_num [avg,allWork,totalFee]
  | succ n ih =>
    have a := ih (by omega) (dropH 1 u)
    have b := rankAvg w hw k n (by omega) u h
    change avg (n+1) u h (fun z => allWork w k n (dropH 1 z)+rankWork w k n z) ≤ _
    rw [avgAdd _ _ _ ((allPay w hw k n).comp (dropMeas 1)) (rankPay w hw k n),
      avgDrop n 1,totalFee]
    linarith only [a,b,sq_nonneg (count (n+1) k * fee w (u 0))]

def wallVisits (k : ℕ) (m : ℝ) : ℕ → Hist → ℝ
  | 0,_ => 0
  | n+1,u => wallVisits k m n (dropH 1 u) +
      exp (log (count (n+1) k)-m-1-u 0)

def coeff (w : ℝ) := 3*w/2 * exp 1

theorem visitNN (k : ℕ) (m : ℝ) (n : ℕ) (u : Hist) : 0 ≤ wallVisits k m n u := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih => exact add_nonneg (ih _) (exp_pos _).le

theorem feeIdentity (w : ℝ) (k : ℕ) (m : ℝ) (n : ℕ) (u : Hist) :
    totalFee w k n u = 1 + coeff w * exp m * wallVisits k m n u := by
  induction n generalizing u with
  | zero => simp [totalFee,wallVisits]
  | succ n ih =>
    rw [totalFee,ih,wallVisits,mul_add,← add_assoc,add_right_inj,fee,coeff]
    have e : exp 1 * exp m * exp (log (count (n+1) k)-m-1-u 0) =
        count (n+1) k * exp (-u 0) := by
      rw [← exp_add,← exp_add,show 1+m+(log (count (n+1) k)-m-1-u 0) =
        log (count (n+1) k)+ -u 0 by ring,exp_add,exp_log (countPos ..)]
    linear_combination -(3*w/2)*e

def chargeAll (w m : ℝ) (k J : ℕ) (h : Hist) :=
  1+exp (-2*m)*allWork w k J h

theorem chargePay (w m : ℝ) (hw : 0 < w) (k J : ℕ) : Pay (chargeAll w m k J) :=
  (Pay.const zero_le_one).add ((Pay.const (exp_pos _).le).mul (allPay w hw k J))

/-- After the discount the entire upper estimate needs only the first
and second moments of the visits, with explicit constants. -/
theorem chargeAvg (w m : ℝ) (hw : 0 < w)
    (k J : ℕ) (span : 6*(J-1) ≤ 11*k) (u h : Hist) :
    avg J u h (chargeAll w m k J) ≤
      1+3 * exp (-m) * coeff w * wallVisits k m J u +
        3/2 * (coeff w * wallVisits k m J u)^2 := by
  unfold chargeAll
  rw [avgAdd _ _ _ (Pay.const zero_le_one) ((Pay.const (exp_pos _).le).mul (allPay w hw k J)),
    avgConst,avgMul]
  apply (add_le_add (le_refl (1:ℝ))
    (mul_le_mul_of_nonneg_left (allAvg w hw k J span u h) (exp_pos _).le)).trans
  rw [feeIdentity w k m]
  have a : exp (-2*m) * exp m = exp (-m) := by rw [← exp_add];congr 1;ring
  have b : exp (-2*m) * exp m^2 = 1 := by
    rw [sq,← exp_add,← exp_add,show -2*m+(m+m)=0 by ring,exp_zero]
  apply le_of_eq
  linear_combination 3 * coeff w * wallVisits k m J u * a + (3/2) * (coeff w * wallVisits k m J u)^2 * b

end
end CapHistory
#print axioms CapHistory.costBound
#print axioms CapHistory.allAvg
#print axioms CapHistory.chargeAvg
