import PairInputStatement
import FarUniform

/-! Evaluate the positive hypothesis at the enclosing integer power
X = R^(Y+T). Both real thresholds then become exact integer powers.
The dyadic enlargement, when used, will be applied only afterward. -/
namespace PairInput
open Finset Real Filter PairBound PairBound.Correlation PairBound.Law PairBound.Law.Far
open scoped Classical
noncomputable section

variable {T Y R X a b n q r : ℕ} {β : ℝ}

def PositiveAt (T Y R : ℕ) : Prop :=
  ∀ (a b : ℕ) (S : Finset ℕ), (∀ n ∈ S, n ≤ R^(Y+T)) →
    (∀ n ∈ S, ∃ q r, q ≤ r ∧ Joint T Y R n a b q r) → S.card ≤ R^(Y+9)

lemma exact_power {s t : ℕ} {u : ℝ} (eq : (s:ℝ)*u = t) (R : ℕ) :
    ((R^s:ℕ):ℝ)^u = ((R^t:ℕ):ℝ) := by
  rw [Nat.cast_pow,Nat.cast_pow,← rpow_natCast_mul (by positivity),eq,rpow_natCast]

lemma actual (ratio : ((Y:ℝ)+T)*β = Y) (hi : n ≤ R^(Y+T)) (le : q ≤ r)
    (h : Joint T Y R n a b q r) : represented β (R^(Y+T)) a b n := by
  have small : (↑(Y+T:ℕ):ℝ)*(1-β) = T := by
    rw [Nat.cast_add]
    linarith only [ratio]
  have cut : (↑(Y+T:ℕ):ℝ)*β = Y := by rw [Nat.cast_add];exact ratio
  refine ⟨hi,h.left.lt,h.right.lt,q,r,h.left.prime,h.right.prime,le.lt_of_ne h.ne,?_,?_,
    (Nat.modEq_iff_dvd' h.left.lt.le).mp h.left.hit,
    (Nat.modEq_iff_dvd' h.right.lt.le).mp h.right.hit⟩
  · rw [exact_power small]
    exact Nat.cast_le.mpr h.right.small
  rw [exact_power cut]
  exact_mod_cast h.big

theorem scales (tp : 0 < T) (gap : 3*T ≤ 2*Y)
    (ratio : ((Y:ℝ)+T)*β = Y) (input : Positive β) :
    ∀ᶠ R : ℕ in atTop, Grid T Y R ∧ PositiveAt T Y R := by
  have pos : 0 < (↑(Y+T:ℕ):ℝ) := by positivity
  let δ := 1 / (↑(Y+T:ℕ):ℝ)
  have exact' : (↑(Y+T:ℕ):ℝ)*(β+δ) = ↑(Y+1:ℕ) := by
    rw [mul_add,show (↑(Y+T:ℕ):ℝ)*δ = 1 by unfold δ;field_simp,
      Nat.cast_add,Nat.cast_add,Nat.cast_one,ratio]
  obtain ⟨C,_,ev⟩ := input δ (by unfold δ;positivity)
  obtain ⟨N,good⟩ := eventually_atTop.mp ev
  filter_upwards [Far.scales tp gap,eventually_ge_atTop N,eventually_ge_atTop ⌈C⌉₊]
    with R grid large cap
  refine ⟨grid,?_⟩
  intro a b S sz obs
  rcases S.eq_empty_or_nonempty with e|ne
  · rw [e,card_empty];exact Nat.zero_le _
  have diff : a ≠ b := by
    obtain ⟨n,m⟩ := ne
    obtain ⟨q,r,_,h⟩ := obs n m
    exact h.distinct grid (sz n m)
  have hi := large.trans (Nat.le_self_pow (show Y+T ≠ 0 by omega) R)
  have estimate := good _ hi a b diff S (by
    intro n m
    obtain ⟨q,r,le,h⟩ := obs n m
    exact actual ratio (sz n m) le h)
  rw [exact_power exact'] at estimate
  have cp := (Nat.le_ceil C).trans (Nat.cast_le.mpr cap)
  apply le_trans _ (Nat.pow_le_pow_right grid.one (show Y+2 ≤ Y+9 by omega))
  rw [pow_succ' R (Y+1)]
  exact_mod_cast estimate.trans (mul_le_mul_of_nonneg_right cp (Nat.cast_nonneg _))

#print axioms actual
#print axioms scales
end
end PairInput
