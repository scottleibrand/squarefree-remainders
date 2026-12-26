import FirstOneShift

/-! Fix a residue modulo nine. Whichever of the two available omissions
passes this test, the remaining coordinates contribute their usual mean. -/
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


lemma fiber (ge : 3 ≤ B) (cy : cycle B (q+1)) (pos : 0 < q) (lo : j < 2^q)
    (x : ℕ) :
    (∑ w : ZMod (rest B), upper B (q+1) 1 j (lift B x w + 2^(q+1))) / (rest B:ℝ)
      ≤ 1 - 9/8 * expected B := by
  obtain ⟨t,opt,ok⟩ := safe_shift x q
  have a := SingleOmission.residue0 ge (q+1) x t
  rw [SingleOmission.coeff,ite_eq_right ok] at a
  have mp : (rest B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (rest_pos _).ne'
  refine (div_le_div_of_nonneg_right (sum_le_sum
    (fun w _ => paired cy pos lo (lift B x w) t opt)) (Nat.cast_nonneg _)).trans_eq ?_
  rw [sum_sub_distrib,sum_scale,size,card_univ,ZMod.card,mul_one,sub_div,div_self mp,a]

lemma nine (ge : 3 ≤ B) (cy : cycle B (q+1)) (pos : 0 < q) (lo : j < 2^q) :
    rate B (q+1) 0 j ≤ 1 - 9/8 * expected B := by
  let f := upper B (q+1) 1 j
  let g x := f (x+2^(q+1))
  have z : rate B (q+1) 0 j = avg (TerminalStatement.product B) g := by
    rw [FirstCurve.rate_eq,zero_add,one_mul,NoHit.frequency,Terminal.product_eq,avg,avg]
    exact congrArg (fun y : ℝ => y / (modulus B:ℝ)) (Stopping.rotate f (modulus_pos B)
      (fun x => NoHit.upper_mod _ _ _ (Nat.mod_modEq x (modulus B)).symm) (2^(q+1))).symm
  have per (x y : ℕ) (e : x ≡ y [MOD modulus B]) : g x = g y :=
    NoHit.upper_mod _ _ _ (e.add_right _)
  rw [z,DyadicEdge.avg_lift ge g per,avg]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum (fun x _ => fiber ge cy pos lo x)) (by positivity)).trans_eq ?_
  rw [sum_scale,size,card_range,mul_div_cancel_left₀ _ (by norm_num : ((9:ℕ):ℝ) ≠ 0)]

lemma expected_lb (B : ℕ) : 8/11 ≤ expected B := by
  have eq : PrimeLawStatement.roster B = primes B := by
    ext p
    rw [PrimeLaw.member,prime_mem,ShiftGap.Allowed]
    tauto
  have a := PrimeLaw.floor B
  rw [PrimeLawStatement.retain,eq] at a
  have u : π^2 ≤ 11 := (pow_le_pow_left₀ pi_pos.le pi_lt_d20.le _).trans (by norm_num)
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) u).trans a

lemma second_half (ge : 3 ≤ B) (cy : cycle B (q+1)) (pos : 0 < q)
    (lo : j < 2^q) :
    rate B (q+1) 0 j ≤ (2 * lateModel B (q+1) 0 + earlyModel B (q+1) 0) / 3 := by
  have e := (NoHit.compare cy 0).1
  rw [empty ge cy,zero_add,pow_one] at e
  rw [empty ge cy]
  linarith only [expected_lb B,nine ge cy pos lo,e]

#print axioms nine
#print axioms second_half

end
end FirstOne
