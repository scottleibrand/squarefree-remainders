import FirstOnePeak

/-! The first half of a binary interval is the extremal stopping rule. -/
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


lemma early (br : NoHit.bracketed 0 a b) : a = 1 - 8/π^2 := by
  have l := expected_limit.const_sub (1:ℝ)
  refine le_antisymm (ge_of_tendsto (l.add PrimeLaw.small) ?_ |>.trans_eq (add_zero _))
    (le_of_tendsto l ?_)
  · filter_upwards [eventually_ge_atTop 3] with B h
    have e := (br B _ (by omega) (common_cycle B)).2.1
    rwa [empty h (common_cycle B)] at e
  filter_upwards [eventually_ge_atTop 3] with B h
  have e := (br B _ (by omega) (common_cycle B)).1
  rwa [empty h (common_cycle B)] at e

lemma limit_peak (br : NoHit.bracketed 0 a b)
    (st : twoStops (noOmission 0) 1 a b) :
    limsup (firstN (noOmission 0)) atTop = (2*b+a)/3 := by
  have y := FirstCurve.midpoint (r:=0) st
  norm_num at y
  refine le_antisymm (le_of_forall_pos_le_add ?_) y
  intro ε ep
  obtain ⟨B,⟨low,l⟩,ge⟩ := ((NoHit.small ep).and (eventually_ge_atTop 3)).exists
  let T := (modulus B).totient
  have cy : cycle B T := common_cycle B
  have enough : 2 ≤ T := by
    have m := cy.2 3 Nat.prime_three (by decide) ge
    have tp := cy.1
    by_contra! ne
    rw [show T=1 by omega] at m
    exact (by decide : ¬(2:ℕ)^1 ≡ 1 [MOD 3^2]) m
  have a0 := br B _ low cy
  have u := FirstCurve.below_peak low cy br st.1
  have k : peak B T 0 = (2*lateModel B T 0 + earlyModel B T 0)/3 := by
    have c : cycle B (T-1+1) := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ T)]
    have eq := peak_eq ge c (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ T)] at eq
  linarith only [k,u,l,a0.1,a0.2.2.1]

theorem answer : FirstOneStatement.conclusion := by
  obtain ⟨a,b,ha,hb,c⟩ := NoHit.exists_limits 0
  obtain ⟨_,st,_⟩ := Stopping.fail_pair ha hb c
  have gap := Stopping.strict c ((NoHit.finite_iff c).mpr NoHit.zero)
  have lo := FirstCurve.minimum c st.1
  have hi := limit_peak c st
  dsimp only [FirstOneStatement.conclusion]
  rw [← early c]
  refine ⟨b,gap,st.1,?_,lo,hi,?_⟩
  · have e := st.2
    norm_num at e
    exact e
  intro x
  rw [FirstCurve.interval (FirstCurve.unit 0),lo,hi]

#print axioms limit_peak
#print axioms answer

end
end FirstOne
