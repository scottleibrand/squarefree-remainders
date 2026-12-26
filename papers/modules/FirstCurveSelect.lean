import FirstCurveStatement
import PrefixFailures

/-! The selection estimate applies to a partial block. Only its main
term scales with the length inspected. The error is measured against
one full block. -/
namespace FirstCurve
open Finset Filter Representation Spread PowerStatement PrefixStatement
open ScreenStatement DyadicStatement
open NoHit (blank raw frequency)
open ZeroStatement (lateModel earlyModel loss)
open FirstCurveStatement
open scoped Topology Classical
noncomputable section

variable {B C T h k r w j m u N H L M : ℕ} {a b z v ε δ : ℝ}

open NoHit (select inject alarm unit trip alarm_avg single account)
open ZeroStatement (miss)
open DyadicLaw (avg)
open Stopping (cut)

lemma alarm_cut (le : B ≤ C) (f : ℕ → ℕ) (len : N ≤ 2^h) :
    cut h N (fun n => flag (alarm B C (select B C f n))) ≤ N * loss B + modulus C := by
  have mp := modulus_pos C
  let g x := flag (alarm B C x)
  have a := DyadicEdge.in_avg (g:=g) mp (fun _ _ => unit _)
  have e : |cut h N (fun n => g (select B C f n)) - N * avg (modulus C) g| ≤ modulus C := by
    rw [cut]
    refine DyadicEdge.partial_sum mp a.1 a.2 (fun _ _ => unit _) ?_
    intro v fit
    rw [avg,mul_div_cancel₀ _ (show (modulus C:ℝ) ≠ 0 from Nat.cast_ne_zero.mpr mp.ne')]
    refine DyadicEdge.permute (u:=fun j => select B C f (input h (2^h-N+(v+j)))) mp ?_
      (fun _ _ => trip B C _)
    intro i hi j hj eq
    have back (t : ℕ) (ht : t < modulus C) :
        input h (2^h-N+(v+t)) + 2*t = input h (2^h-N+v) := by
      rw [input,input,pow_succ,pow_succ];omega
    have z : 2*i ≡ 2*j [MOD modulus C] :=
      Nat.ModEq.add_left_cancel (inject le f eq) (by rw [back i hi,back j hj])
    exact (Nat.ModEq.cancel_left_of_coprime (modulus_odd C).symm z).eq_of_lt_of_lt hi hj
  unfold g at e
  rw [alarm_avg,(PrimeLaw.finite_error le).1] at e
  have d := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (PrimeLaw.floor C) (PrimeLaw.retain_pos B).le) (Nat.cast_nonneg N)
  unfold ZeroStatement.loss
  linarith only [(abs_le.mp e).2,d]

lemma select_cut (low : 2 ≤ B) (le : B ≤ C) (f : ℕ → ℕ) (len : N ≤ 2^h) :
    cut h N (fun n => flag (miss B f n)) ≤
      N * loss B + modulus C + (2:ℝ)^h * (4 * modulus B / (C:ℝ)) := by
  have cp : 0 < C := by omega
  let x i := input h (2^h-N+i)
  have remote (y : ℕ) :
      (∑ i ∈ range N, flag (NoHit.big C y (x i))) ≤ (2:ℝ)^(h+2) * (1/(C:ℝ)) := by
    refine le_trans ?_ (single cp h y)
    apply sum_le_sum_of_injOn (fun i => 2^h-N+i)
    · exact fun _ _ _ _ e => Nat.add_left_cancel e
    · intro i m; obtain ⟨j,hj,rfl⟩ := mem_image.mp m
      exact mem_range.mpr (by have := mem_range.mp hj;omega)
    · exact fun _ _ => le_rfl
    exact fun _ _ _ => nn _
  refine (sum_le_sum (s:=range N) (fun i _ => account low le f (x i))).trans ?_
  rw [sum_add_distrib,sum_comm (f:=fun i j => flag (NoHit.big C (f j) (x i)))]
  refine add_le_add (alarm_cut le f len) ((sum_le_sum (fun a _ => remote (f a))).trans_eq ?_)
  rw [sum_scale,size,card_range,pow_add]
  ring

lemma transfer_cut (low : 2 ≤ B) (r : ℕ) (ep : 0 < ε) :
    ∀ᶠ h in atTop, ∀ N ≤ 2^h,
      cut h N (blank B h (h-r)) ≤ cut h N (noOmission r) ∧
      cut h N (noOmission r) ≤ cut h N (blank B h (h-r)) + N*loss B + (2:ℝ)^h * ε := by
  have lim := tendsto_natCast_atTop_atTop (R:=ℝ)
  obtain ⟨C,le,p⟩ := ((eventually_ge_atTop B).and
    ((lim.const_div_atTop (4*modulus B)).eventually (gt_mem_nhds (half_pos ep)))).exists
  filter_upwards [NoHit.powDecay (modulus C) (half_pos ep)] with h e N len
  obtain ⟨f,q⟩ := NoHit.account_blank B h (h-r)
  have ok (i : ℕ) (hi : i ∈ range N) := q (2^h-N+i) (by have := mem_range.mp hi;omega)
  have eq : cut h N (noOmission r) = cut h N (raw (h-r)) := by
    apply sum_congr rfl
    intro i hi
    rw [noOmission,Stopping.omission (show 2^h-N+i < 2^h by have := mem_range.mp hi;omega)]
    rfl
  rw [eq]
  refine ⟨sum_le_sum fun i hi => (ok i hi).1, (sum_le_sum
    (s:=range N) (fun i hi => (ok i hi).2)).trans ?_⟩
  rw [sum_add_distrib,add_assoc]
  refine add_le_add le_rfl ((select_cut low le f len).trans ?_)
  have m := mul_le_mul_of_nonneg_left p.le (show (0:ℝ) ≤ 2^h by positivity)
  rw [div_lt_iff₀ (by positivity)] at e
  linarith only [e,m]

#print axioms select_cut
#print axioms transfer_cut

end
end FirstCurve
