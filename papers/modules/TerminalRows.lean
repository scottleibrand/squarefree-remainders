import TerminalPeriod

/-! The earlier signed large-square bound pays once at the full
height. It bounds every shorter alphabet of additions simultaneously. -/
namespace Terminal
open Finset Filter BinaryLayer Spread Representation TerminalStatement
open scoped Classical
noncomputable section
variable {B T j m h L y r k : ℕ} {δ : ℝ}

def controlled (B T h m : ℕ) (δ : ℝ) :=
  ∀ k : ℕ, h = k+(m+1)+2 → ∀ L ≤ h, ∀ y, Odd y → y ≤ 2^(h+1) →
    ¬PlusRow.unusual B δ h m y →
    |size (PlusRow.subs (m+1) y (slots L)) -
      model B T (m+1) (opposite B y)*(L.choose (m+1):ℝ)| ≤
        30*δ*((k+(m+1)).choose (m+1):ℝ)

lemma recombine (le : L ≤ h) (cy : cycle B T) (dp : 0 < δ)
    (sc : (h:ℝ)^j ≤ 2*((k+j).descFactorial j:ℝ)) (ok : sampling B T h j δ)
    (gap : total h j (safe B (opposite B y)) - total h j (PlusRow.win y) ≤
      12*δ*(h:ℝ)^j) :
    |size (PlusRow.subs j y (slots L)) - model B T j (opposite B y)*(L.choose j:ℝ)| ≤
      30*δ*((k+j).choose j:ℝ) := by
  let x := opposite B y
  let a := model B T j x
  have unit : 0 ≤ a ∧ a ≤ 1 := model_range cy.1 B j x
  obtain ⟨err,trim⟩ := ok L le x
  obtain ⟨lo,hi⟩ := restrict_loss le B j y
  obtain ⟨z,t⟩ := PlusRow.restrict (Subset.refl (slots L)) j y
  rw [slots_card] at t
  have nn' := z.trans t
  have e : |(j.factorial:ℝ)*size (PlusRow.subs j y (slots L)) - a*(L.descFactorial j:ℝ)| ≤
      15*δ*(h:ℝ)^j := by
    have u := mul_nonneg unit.1 nn'
    have v := mul_le_of_le_one_left nn' unit.2
    have p := mul_nonneg dp.le (by positivity : 0 ≤ (h:ℝ)^j)
    rw [abs_le] at err ⊢
    unfold a x at *
    constructor <;> linarith only [err,trim,lo,hi,gap,z,t,u,v,p]
  have d := e.trans (mul_le_mul_of_nonneg_left sc (by positivity : 0 ≤ 15*δ))
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,Nat.cast_mul,mul_left_comm a,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < (j.factorial:ℝ))] at d
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (j.factorial:ℝ))
  exact d.trans_eq (by ring)

theorem uniform_rows (cy : cycle B T) (dp : 0 < δ) (tail : Tail r B δ)
    (large : r ≤ m) : ∀ᶠ h : ℕ in atTop, controlled B T h m δ := by
  obtain ⟨R,hR⟩ := exists_nat_gt (1/δ)
  have rp : 0 < (R:ℝ) := (by positivity : 0 < 1/δ).trans hR
  have sm : 1/(R:ℝ) ≤ δ := by
    rw [div_le_iff₀ rp,mul_comm]
    exact (div_lt_iff₀ dp).mp hR |>.le
  filter_upwards [local_period cy dp m,scale (m+1),eventually_ge_atTop (2^(2*R)),
    eventually_ge_atTop (m+2)] with h ok sc big cap
  intro k eq L le y odd up good
  have a := (PlusRow.losses tail large (by exact_mod_cast rp : 0 < R) sm dp big cap odd up good).2
  have fit : y ≤ PlusRow.pad B (PlusRow.height h m) :=
    (Nat.le_add_right y (m*2^h)).trans ((PlusRow.wide h m up).le.trans (PlusRow.pad_ge ..))
  rw [change fit] at a
  exact recombine le cy dp (sc k eq) ok a

#print axioms uniform_rows
end
end Terminal
