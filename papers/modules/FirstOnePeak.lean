import FirstOneNine

/-! A cutoff maximizes the cumulative average when all bins already
read have rates at least that average and all remaining bins have
rates at most that average. -/
namespace FirstOne
open Finset Filter Representation Spread PrefixStatement Real
open FirstCurveStatement
open ZeroStatement (earlyModel lateModel)
open DyadicLaw (avg)
open DyadicEdge (lift rest rest_pos)
open NoHit (silent upper)
open scoped Topology Classical
noncomputable section

variable {B T q j m M : ℕ} {a b v : ℝ}

variable {r K : ℕ}

lemma flip_bound {f : ℕ → ℝ} (low : ∀ i < K, f i ≤ v) (high : ∀ i, K ≤ i → i < M → v ≤ f i)
    (mle : m ≤ M) :
    (∑ j ∈ range K, f j) - K*v ≤ (∑ j ∈ range m, f j) - m*v := by
  rcases le_total m K with l|l
  · have a : ∑ j ∈ Ico m K, f j ≤ ((K:ℝ)-m)*v := by
      refine (sum_le_sum (fun j hj => low j (mem_Ico.mp hj).2)).trans_eq ?_
      rw [sum_scale,size,Nat.card_Ico,Nat.cast_sub l]
    rw [← sum_range_add_sum_Ico f l]
    linarith only [a]
  have a : ((m:ℝ)-K)*v ≤ ∑ j ∈ Ico K m, f j := by
    refine le_trans (le_of_eq ?_) (sum_le_sum (s:=Ico K m)
      (fun j hj => high j (mem_Ico.mp hj).1 ((mem_Ico.mp hj).2.trans_le mle)))
    rw [sum_scale,size,Nat.card_Ico,Nat.cast_sub l]
  rw [← sum_range_add_sum_Ico f l]
  linarith only [a]

lemma maximal (le : K ≤ count T r)
    (low : ∀ i < K, rate B T r i ≤ v)
    (high : ∀ i, K ≤ i → i < count T r → v ≤ rate B T r i)
    (eq : point B T r K = v) : peak B T r = v := by
  obtain ⟨m,mle,att⟩ := FirstCurve.attained B T r
  have a := flip_bound low high mle
  refine le_antisymm ?_ (eq.symm.trans_le (FirstCurve.grid_range B le).2)
  rw [att,point,div_le_iff₀ (FirstCurve.denom mle)]
  rw [point,div_eq_iff (FirstCurve.denom le).ne'] at eq
  linarith only [a,eq]

lemma first_half (cy : cycle B (q+1)) (ge : 2^q ≤ j)
    (lt : j < count (q+1) 0) :
    rate B (q+1) 0 j = earlyModel B (q+1) 0 := by
  obtain ⟨l,u⟩ := NoHit.cap (r:=0) cy rfl lt
  rw [FirstCurve.rate_eq,NoHit.early_eq cy]
  refine le_antisymm l (u ?_)
  rw [zero_add,one_mul,Nat.add_sub_cancel,pow_succ]
  omega

lemma center (cy : cycle B (q+1)) :
    point B (q+1) 0 (2^q) =
      (2*lateModel B (q+1) 0 + earlyModel B (q+1) 0)/3 := by
  have w : count (q+1) 0 = 2^q + 2^q := by rw [count,zero_add,one_mul,pow_succ,Nat.mul_two]
  have s : (∑ i ∈ range (2^q), rate B (q+1) 0 (2^q+i)) =
      (2:ℝ)^q * earlyModel B (q+1) 0 := by
    refine (sum_congr rfl (fun i hi => first_half cy (Nat.le_add_right _ _)
      (by rw [w];exact Nat.add_lt_add_left (mem_range.mp hi) _))).trans ?_
    rw [sum_scale,size,card_range,Nat.cast_pow,Nat.cast_ofNat]
  have total := FirstCurve.rate_total B (q+1) 0
  rw [w,sum_range_add,s,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at total
  rw [point,div_eq_iff (FirstCurve.denom (by rw [w];omega)).ne',w,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  linarith only [total]

lemma peak_eq (ge : 3 ≤ B) (cy : cycle B (q+1)) (pos : 0 < q) :
    peak B (q+1) 0 = (2*lateModel B (q+1) 0 + earlyModel B (q+1) 0)/3 := by
  refine maximal (K:=2^q) ?_ (fun i hi => second_half ge cy pos hi) ?_ (center cy)
  · rw [count,zero_add,one_mul,pow_succ];omega
  intro i l u
  rw [first_half cy l u]
  linarith only [(NoHit.compare cy 0).2]

#print axioms maximal
#print axioms peak_eq

end
end FirstOne
