import TripleForward
namespace TripleCount
open Real Finset TripleEntropy
noncomputable section

lemma capOne (i K : ℕ) : 1 ≤ capped i K := by
  have eq : term i K 0 = 1 := by rw [leftTerm i K 0 (Nat.zero_le _)];simp [words]
  refine eq.ge.trans ?_
  exact single_le_sum (f:=term i K) (fun j _ => by unfold term words;positivity)
    (mem_range.mpr (Nat.succ_pos _))

lemma clockFin {n : ℕ} (x : Times n) (f : ℕ → ℝ → ℝ) :
    clockSum x f = ∑ i : Fin n, f (i.val+1) (partialTime x (i.val+1)) :=
  (Fin.sum_univ_eq_sum_range (fun i => f (i+1) (partialTime x (i+1))) n).symm

/-- Quantities involving only the original size, count and fixed window. -/
structure Allowance (N n : ℕ) (w Z : ℝ) : Prop where
  startPos : 0 ≤ start N
  size : (n:ℝ) ≤ exp (L N)^2
  mass : exp (start N + duration N) * Z ≤ log N / 12
  erode : ((L N)^4 + stride (L N))*exp (-(start N))*Z ≤ 1/2
  loss : (n:ℝ)^2*(2*stride (L N)) + (4*w+2*stride (L N))*exp (-(start N))*Z ≤ 1/2

theorem totals {N n K : ℕ} {w Z : ℝ} (hw : 0 < w) (h : Allowance N n w Z)
    (x : Times n) (pos : ∀ i, 0 ≤ x i)
    (small : clockSum x (sizeTerm (duration N)) ≤ Z)
    (fan : clockSum x (fanTerm K) ≤ Z)
    (cap : clockSum x (overlapTerm K) ≤ Z) :
    Track N w (arrivals (start N) x) := by
  have ps : 0 < stride (L N) := exp_pos _
  have pf : 0 ≤ (4*w+2*stride (L N))*exp (-(start N)) := by positivity
  have up := nondecreasing pos
  refine ⟨fun i j hij => add_le_add_left (up (Nat.succ_le_succ hij)) _,
    fun i => add_nonneg (by simpa [partialTime] using up (Nat.zero_le (i.val+1)))
      h.startPos,h.size,?_,?_,K,?_,?_⟩
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left small (exp_pos _).le).trans h.mass)
    rw [clockFin,mul_sum]
    apply sum_le_sum
    intro i _
    unfold sizeTerm arrivals
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left cap (by positivity)).trans h.erode)
    rw [clockFin,mul_sum]
    apply sum_le_sum
    intro i _
    unfold overlapTerm arrivals
    rw [div_eq_mul_inv,←exp_neg,neg_add,exp_add]
    have b := mul_le_mul_of_nonneg_right (capOne (i.val+1) K)
      (show 0 ≤ ((L N)^4+stride (L N))*exp (-start N)*exp (-partialTime x (i.val+1))
        by positivity)
    linarith only [b]
  · have b : (4*w+2*stride (L N))*exp (-(start N))*Z ≤ 1 := by
      linarith [h.loss,show 0 ≤ (n:ℝ)^2*(2*stride (L N)) by positivity]
    have c := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left fan pf).trans b)
      (exp_pos (log (3/2)*K)).le
    rw [mul_one,clockFin,mul_sum,mul_sum] at c
    refine le_trans ?_ c
    apply sum_le_sum
    intro i _
    unfold arrivals fanTerm
    rw [exp_sub,exp_sub,mul_comm (log 3),exp_nat_mul,exp_log (by norm_num : 0 < (3:ℝ)),
      exp_add,exp_neg]
    apply le_of_eq
    field_simp
  · apply le_trans _ h.loss
    apply add_le_add_right
    refine le_trans ?_ (mul_le_mul_of_nonneg_left cap pf)
    rw [clockFin,mul_sum]
    apply sum_le_sum
    intro i _
    unfold overlapTerm arrivals
    rw [div_eq_mul_inv,←exp_neg,neg_add,exp_add]
    exact le_of_eq (by ring)
end
end TripleCount
#print axioms TripleCount.totals
