import FirstCurveBins

/-! Any partial bin costs at most one boundary point and one incomplete
period. This bound is independent of the chosen stopping index. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}

open NoHit (upper upper_mod)
open DyadicEdge (root root_inj)
open DyadicLaw (avg)

lemma regular (B L d j w v n : ℕ) :
    |(∑ i ∈ range n, upper B L d j (root B w (v+i))) -
      n * frequency B L d j| ≤ modulus B := by
  have p := modulus_pos B
  have z := DyadicEdge.in_avg (g:=upper B L d j) p (fun _ _ => NoHit.unit _)
  refine DyadicEdge.partial_sum p z.1 z.2 (fun _ _ => NoHit.unit _) ?_
  intro a _
  rw [frequency,avg,mul_div_cancel₀ _ (show (modulus B:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr p.ne')]
  simp only [← Nat.add_assoc]
  exact DyadicEdge.permute (u:=fun i => root B w (v+a+i)) p
    (fun _ hi _ hj => root_inj B w _ hi hj)
    (fun _ _ => upper_mod L d j (Nat.mod_modEq _ _).symm)

def localFlag (B r h i : ℕ) := blank B h (h-r) (input h i)

lemma piece (cy : cycle B T) (e : h = w+(r+1)*T)
    (le : m ≤ count T r) (fit : m = count T r → u = 0) (last : u ≤ 2^w) :
    |(∑ i ∈ range u, localFlag B r h (m*2^w+i)) - u * rate B T r m| ≤
      1 + modulus B := by
  rcases Nat.eq_zero_or_pos u with hu|hu
  · simp only [hu,sum_range_zero,Nat.cast_zero,zero_mul,sub_self,abs_zero]
    positivity
  have lt : m < 2^((r+1)*T) := lt_of_le_of_ne le (fun x => hu.ne' (fit x))
  have eh : r+1 ≤ (r+1)*T := Nat.le_mul_of_pos_right _ cy.1
  rw [rate_eq]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    (regular B ((r+1)*T) (r+1) m w (m*2^w) u))
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hu) ?_]
  · rw [abs_le]
    exact ⟨neg_le_sub_iff_le_add.mpr (by
      exact (flag_le_one _).trans (le_add_of_nonneg_left (nn _))),
      sub_le_self _ (nn _) |>.trans (flag_le_one _)⟩
  intro i hi ne
  rw [localFlag,NoHit.upper_formula cy e (show h-r+(r+1)=h+1 by omega)
    lt (Nat.pos_of_ne_zero ne) ((mem_range.mp hi).trans_le last),sub_self,abs_zero]

def error (B T r : ℕ) : ℝ := ((count T r:ℝ)+1) * (1+modulus B)

lemma rest_cost (cy : cycle B T) (e : h = w+(r+1)*T)
    (le : m ≤ count T r) (fit : m = count T r → u = 0) (last : u ≤ 2^w) :
    |(∑ i ∈ range (m*2^w+u), localFlag B r h i) -
      ((2:ℝ)^w * (∑ j ∈ range m, rate B T r j) + u * rate B T r m)| ≤
      error B T r := by
  have main : |(∑ i ∈ range (m*2^w), localFlag B r h i) -
      (2:ℝ)^w * (∑ j ∈ range m, rate B T r j)| ≤
        m * (1+(modulus B:ℝ)) := by
    rw [NoHit.by_batch,mul_sum,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine (sum_le_sum (g:=fun _ => 1+(modulus B:ℝ)) (fun i hi => ?_)).trans_eq ?_
    · have lt := (mem_range.mp hi).trans_le le
      have a := piece cy e lt.le (fun q => (lt.ne q).elim) (le_refl (2^w))
      rw [Nat.cast_pow,Nat.cast_ofNat] at a
      exact a
    rw [sum_scale,size,card_range]
  rw [sum_range_add,add_sub_add_comm]
  refine (abs_add_le ..).trans ((add_le_add main (piece cy e le fit last)).trans ?_)
  have x := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr le)
    (show 0 ≤ 1 + (modulus B:ℝ) by positivity)
  unfold error
  linarith only [x]

#print axioms rest_cost

end
end FirstCurve
