import PairEndProbe
import ProbeSlab
import ProbeLower

/-! Comparing the original one-power exceptions against missing some
count in the entire range 1 to H−2. The main factor is independent of
the error slack, using the unchanged central estimate 423/709. -/
namespace PairEnd.Probes
open Finset Filter Real Probe
open scoped Classical Topology
noncomputable section
variable {K : ℕ} {ε : ℝ}
open PowerStatement (few)
open ProbeStatement (fails A)
open CutoffStatement (misses)
open ExceptionQuestion (exceptional E bound atMost saving)

def bounds : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
    E X ≤ A X + 1 ∧ A X ≤ G * E X + C * (X:ℝ)^(5/8+ε)

def statement : Prop :=
  bounds ∧
  (∀ β : ℝ, 5/8 < β → (bound E β ↔ bound A β)) ∧
  (∀ β : ℝ, 5/8 ≤ β → (atMost E β ↔ atMost A β)) ∧
  (saving E ↔ saving A)

lemma middle (mid : few (misses K K)) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : ℕ,
      band (misses K K) (W+K) ≤ C*((2:ℝ)^W)^(5/8+ε) := by
  let β := (5:ℝ)/8+ε
  have a : 0 < β-423/709 := by unfold β;linarith only [ep]
  obtain ⟨C,cp,bound⟩ := mid _ a
  refine ⟨C*((2:ℝ)^(K+1))^β,by positivity,fun W => ?_⟩
  have z := bound (2^(W+K+1)) (by positivity)
  rw [add_sub_cancel, Nat.cast_pow,Nat.cast_ofNat,show W+K+1 = K+1+W by omega,
    pow_add (2:ℝ),Real.mul_rpow (by positivity) (by positivity),← mul_assoc] at z
  have sub : Ioc (2^(W+K)) (2^(W+K+1)) ⊆ Ioc 0 (2^(W+K+1):ℕ) :=
    Ioc_subset_Ioc_left (Nat.zero_le _)
  refine le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter (misses K K) sub))) ?_
  rwa [show W+K+1 = K+1+W by omega]

lemma one_band (mid : few (misses K K)) (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ W : ℕ in atTop,
      band fails (W+K) ≤ factor K * band exceptional W + D*((2:ℝ)^W)^(5/8+ε) := by
  obtain ⟨C,cp,u⟩ := governs_five ep
  obtain ⟨J,s⟩ := eventually_atTop.mp u
  obtain ⟨B,bp,old⟩ := base ep
  obtain ⟨M,mp,core⟩ := middle mid ep
  let β := (5:ℝ)/8+ε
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

theorem upper : ∃ G : ℝ, 0 < G ∧ ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      total fails X ≤ G * total exceptional X + C*(X:ℝ)^(5/8+ε) := by
  obtain ⟨K,kp,mid⟩ := Cutoff.inside
  have gp : 0 < factor K := by
    have : 0 < K := by omega
    unfold factor
    positivity
  refine ⟨factor K,gp,fun ε ep => ?_⟩
  obtain ⟨D,dp,h⟩ := one_band mid ep
  exact aggregate_scaled gp (by omega : 1 ≤ K) dp (by positivity) h

theorem sandwich : bounds := by
  obtain ⟨G,gp,h⟩ := upper
  refine ⟨G,gp,fun ε ep => ?_⟩
  obtain ⟨C,cp,step⟩ := h ε ep
  exact ⟨C,cp,fun X xp => ⟨Probe.original X,step X xp⟩⟩

theorem same {β : ℝ} (bp : 5/8 < β) : bound E β ↔ bound A β := by
  have pos : 0 < β := lt_trans (by norm_num) bp
  constructor
  · rintro ⟨K,kp,u⟩
    obtain ⟨G,gp,h⟩ := sandwich
    obtain ⟨C,cp,v⟩ := h (β-5/8) (sub_pos.mpr bp)
    refine ⟨G*K+C,by positivity,fun X xp => ?_⟩
    have b := (v X xp).2
    rw [add_sub_cancel] at b
    rw [add_mul,mul_assoc]
    exact b.trans (add_le_add (mul_le_mul_of_nonneg_left (u X xp) gp.le) le_rfl)
  rintro ⟨K,kp,u⟩
  refine ⟨K+1,by positivity,fun X xp => (Probe.original X).trans ?_⟩
  rw [add_mul,one_mul]
  exact add_le_add (u X xp) (one_le_rpow (by exact_mod_cast xp) pos.le)

lemma relax {f : ℕ → ℝ} (h : saving f) :
    ∃ γ : ℝ, 5/8 < γ ∧ γ < 1 ∧ bound f γ := by
  obtain ⟨β,bp,K,kp,u⟩ := h
  let γ := max β (2/3:ℝ)
  refine ⟨γ,lt_of_lt_of_le (by norm_num : (5:ℝ)/8 < 2/3) (le_max_right ..),
    max_lt bp (by norm_num),K,kp,fun X xp => (u X xp).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast xp) (le_max_left ..)) kp.le

theorem result : statement := by
  refine ⟨sandwich,fun _ bp => same bp,fun _ bp => ⟨fun u γ gp =>
    (same (bp.trans_lt gp)).mp (u γ gp),fun u γ gp =>
    (same (bp.trans_lt gp)).mpr (u γ gp)⟩,?_⟩
  constructor
  · intro h
    obtain ⟨γ,gp,lt,e⟩ := relax h
    exact ⟨γ,lt,(same gp).mp e⟩
  intro h
  obtain ⟨γ,gp,lt,e⟩ := relax h
  exact ⟨γ,lt,(same gp).mpr e⟩

#print axioms sandwich
#print axioms result

end
end PairEnd.Probes
