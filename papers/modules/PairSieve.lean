import PairSieveCombine
import PairSieveSupply

/-! Large-V dyadic estimate for the 5/8 comparison, conditional
only on the tent-completion statement. -/
namespace PairSieve
open Finset Filter Real
open scoped Classical
noncomputable section

theorem ready {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Ready X (scale X) ((X:ℝ)^ε) ∧ 2 ≤ scale X := by
  have big := (tendsto_rpow_atTop (show (0:ℝ)<1/40 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [supply ep,divisor_eventually ep,harmonic_eventually ep,
    eventually_ge_atTop 6,big.eventually (eventually_ge_atTop 2)] with X sup div harm xp hi
  have ge : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  refine ⟨⟨xp,one_le_rpow ge ep.le,div,harm,?_⟩,hi⟩
  intro h t hp hx tn tx
  obtain ⟨P,many,aux⟩ := sup h t hp hx tn tx
  refine ⟨P,by rw [scale_square];exact many,?_⟩
  intro p m
  unfold Auxiliary
  rw [scale_square]
  exact aux p m

theorem large (completion : Completion) : PairBox.large (5/8) := by
  obtain ⟨A,ap,off⟩ := completion
  intro δ dp
  refine ⟨8*(12+262*A),by positivity,?_⟩
  filter_upwards [ready (show 0 < δ/7 by positivity)] with X hx
  intro U V vp vu _ top bot t tn tx S valid
  apply (combine (A:=A) off ap hx.1 (dimensions hx.2 vp vu top bot) vu tn tx valid).trans
  have xp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by have := hx.1.large; omega)
  rw [scale_pow, ← rpow_mul_natCast xp.le, mul_assoc _ ((X:ℝ)^_), ← rpow_add xp]
  push_cast
  exact le_of_eq (by congr 2;ring)

#print axioms large
end
end PairSieve
