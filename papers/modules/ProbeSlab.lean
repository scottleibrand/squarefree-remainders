import ProbeBind
import ProbeBaseline
import CutoffInterior

/-! Choose the width K once. Every exceptional count near the two
ends costs a fixed multiple of the earlier one-power exceptional count. -/
namespace Probe
open Finset Filter Real
open TowellAllStatement (pool)
open TowellStatement (sample observed)
open scoped Classical Topology
noncomputable section
variable {P S : Finset ℕ} {n s W K L X k i b N : ℕ} {ε β C γ : ℝ}
open PowerStatement (U H few)
open ProbeStatement (fails)
open CutoffStatement (misses)
open ExceptionQuestion (exceptional)

def factor (K : ℕ) : ℝ := 2*K*(2^K*2 : ℝ)

lemma step (mid : few (misses K K)) (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ W : ℕ in atTop,
      band fails (W+K) ≤ factor K * band exceptional W + D*((2:ℝ)^W)^(28/43+ε) := by
  obtain ⟨C,cp,u⟩ := uniform ep
  obtain ⟨J,s⟩ := eventually_atTop.mp u
  obtain ⟨B,bp,old⟩ := baseline ep
  obtain ⟨M,mp,core⟩ := center mid ep
  let β := (28:ℝ)/43+ε
  let T := ((2:ℝ)^(K+1))^β
  let D := M + 2*K*((2:ℝ)^K*B + (2^K+1)*(C*T))
  have tp : 0 < T := by unfold T;positivity
  refine ⟨D,by unfold D;positivity,?_⟩
  filter_upwards [old,eventually_ge_atTop (J+1)] with W h large
  have gt : W+K+1 < 2^(W+K+1) := Nat.lt_two_pow_self
  have q := collect (s (2^(W+K+1)) (by omega)) cp (by omega : 1 ≤ W) (K:=K) le_rfl
  have scale : ((↑(2^(W+K+1):ℕ):ℝ))^β = T*((2:ℝ)^W)^β := by
    rw [Nat.cast_pow,Nat.cast_ofNat,show W+K+1=K+1+W by omega,
      pow_add,mul_rpow (by positivity) (by positivity)]
  unfold price at q
  change band fails _ ≤ _ + 2*K*((2:ℝ)^K*_+(2^K+1)*(C*((↑(2^(W+K+1):ℕ):ℝ))^β)) at q
  rw [scale] at q
  refine q.trans ?_
  have e := add_le_add (core W) (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^K))
      (le_refl (((2:ℝ)^K+1)*(C*(T*((2:ℝ)^W)^β))))) (by positivity : (0:ℝ) ≤ 2*K))
  refine e.trans_eq ?_
  unfold factor D β
  ring

theorem broad : ∃ G : ℝ, 0 < G ∧ ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      total fails X ≤ G * total exceptional X + C*(X:ℝ)^(28/43+ε) := by
  obtain ⟨K,kp,mid⟩ := Cutoff.inside
  have gp : 0 < factor K := by
    have : 0 < K := by omega
    unfold factor
    positivity
  refine ⟨factor K,gp,fun ε ep => ?_⟩
  obtain ⟨D,dp,h⟩ := step mid ep
  exact aggregate_scaled gp (by omega : 1 ≤ K) dp (by positivity) h

#print axioms step
#print axioms broad

end
end Probe
