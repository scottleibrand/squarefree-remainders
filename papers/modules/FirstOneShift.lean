import FirstOneStatement
import FirstCurveConclusion
import SingleNine

/-! The empty-set failure flag is the complement of the finite profile.
Among two adjacent powers one can always avoid divisibility by nine. -/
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

open SingleOmission (flag0)
open NoHit (possible)
open BinaryLayer (test)

lemma reflected (B T x : ℕ) : silent B 0 x = 1 - model B T 0 x := by
  have iff0 : possible B 0 x ↔ test B x ∅ := by
    rw [possible]
    exact ⟨fun ⟨s,h,_,t⟩ => by rwa [card_eq_zero.mp h] at t,
      fun h => ⟨∅,rfl,by simp,h⟩⟩
  rw [silent,iff0,flag0]
  by_cases h : test B x ∅
  · rw [no (not_not.mpr h),yes h,sub_self]
  rw [yes h,no h,sub_zero]

lemma empty (ge : 3 ≤ B) (cy : cycle B T) :
    earlyModel B T 0 = 1-expected B := by
  have a := SingleOmission.first ge T
  change avg (TerminalStatement.product B) (model B T 0) = _ at a
  have mp : (modulus B:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (modulus_pos _).ne'
  rw [Terminal.product_eq] at a
  rw [NoHit.early_eq cy,NoHit.bottom,← a,avg,avg]
  simp only [reflected B T,sum_sub_distrib,sum_scale,size,card_range,
    mul_one,sub_div,div_self mp]

lemma safe_shift (a q : ℕ) :
    ∃ t, (t=0 ∨ t=2^q) ∧ (a+t)%9 ≠ 0 := by
  by_cases e : a%9 = 0
  · refine ⟨2^q,Or.inr rfl,?_⟩
    rw [Nat.add_mod,e,zero_add,Nat.mod_mod]
    intro z
    have d : 9 ∣ (2:ℕ)^q := Nat.dvd_of_mod_eq_zero z
    have c := (modulus_odd 3).pow_left q
    rw [mod_nine] at c
    have bad := c.symm
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_left d] at bad
    contradiction
  exact ⟨0,Or.inl rfl,e⟩

lemma paired (cy : cycle B (q+1)) (pos : 0 < q) (lo : j < 2^q) (x t : ℕ)
    (opt : t=0 ∨ t=2^q) :
    upper B (q+1) 1 j (x+2^(q+1)) ≤ 1 - model B (q+1) 0 (x+t) := by
  rw [← reflected]
  rcases opt with rfl|rfl
  · exact Stopping.top_digit (r:=0) cy le_rfl (by omega) (by rw [pow_succ];omega) x
  rw [pow_succ,Nat.mul_two,← add_assoc]
  exact Stopping.top_digit (r:=0) cy (Nat.le_succ _) (by omega) lo _

#print axioms empty
#print axioms paired

end
end FirstOne
