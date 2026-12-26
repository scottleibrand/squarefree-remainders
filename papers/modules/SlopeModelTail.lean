import SlopeModelCover

/-! A deficit of cW survivors below the best periodic fraction has
probability at most exp(-c' W log W) for each fixed c' below c. -/
namespace Slope
open Finset Filter Real TowellStatement
open scoped Classical
noncomputable section

variable {P S : Finset ℕ} {W p t : ℕ} {F : Score} {a c x : ℝ} {f : ℕ → ℕ}

lemma large_log (u : ℝ) : ∀ᶠ W : ℕ in atTop, u ≤ log W :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop u)

theorem sharp {a c : ℝ} (small : c < ShiftGap.Envelope.θ - a) :
    ∀ᶠ W : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      prob P (Probe.powers W) (a*W) ≤ exp (-c * W * log W) := by
  obtain ⟨γ,lo,hi⟩ := exists_between (by linarith : a+c < ShiftGap.Envelope.θ)
  have gap : 0 < γ-a-c := by linarith
  filter_upwards [ShiftGap.Envelope.uniform hi,large_log (4/(γ-a-c)),eventually_gt_atTop 0]
    with W count big wp
  intro P pr
  apply (finite_bound wp count pr (a*W)).trans
  rw [exp_le_exp]
  have s := mul_le_mul_of_nonneg_left ((div_le_iff₀ gap).mp big) (Nat.cast_nonneg (α:=ℝ) W)
  linarith only [s]

theorem tail {a A : ℝ} (small : a < ShiftGap.Envelope.θ) (pos : 0 < A) :
    ∀ᶠ W : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) →
      prob P (Probe.powers W) (a*W) ≤ exp (-A * W) := by
  obtain ⟨c,cp,lt⟩ := exists_between (sub_pos.mpr small)
  filter_upwards [sharp lt,large_log ((A+A)/c)] with W step big
  intro P pr
  apply (step P pr).trans
  rw [exp_le_exp]
  have cap : A ≤ log W * c := (le_add_of_nonneg_right pos.le).trans ((div_le_iff₀ cp).mp big)
  linarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg (α:=ℝ) W)]

#print axioms sharp
#print axioms tail

end
end Slope
