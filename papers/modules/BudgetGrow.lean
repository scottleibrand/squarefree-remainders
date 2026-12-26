import BudgetGrowFront

/-! A uniform floor at weight r passes to every fixed larger weight
and to the legal choices at weight r, with arbitrary positive slack.
The modular test still uses the same budget exponent. -/
namespace Budget
open Filter PowerStatement BudgetStatement
open ShiftGap.Envelope (Good)
open RosterStatement (weight)
noncomputable section

namespace Grow

lemma eventually_room {a b : ℝ} (r : ℕ) (lt : a < b) :
    ∀ᶠ h : ℕ in atTop, r < h ∧ (r:ℝ) ≤ (b-a)*h := by
  obtain ⟨J,high⟩ := exists_nat_gt ((r:ℝ)/(b-a))
  filter_upwards [eventually_gt_atTop r,eventually_ge_atTop J] with h rh le
  refine ⟨rh,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp (high.le.trans (Nat.cast_le.mpr le))

lemma step {r : ℕ} {a b : ℝ} (lt : a < b) (fb : floorAt r b) :
    floorAt (r+1) a := by
  obtain ⟨γ,gp,ev⟩ := fb
  refine ⟨γ,gp,?_⟩
  filter_upwards [ev,eventually_room r lt] with h ok room
  intro P pr cheap n
  exact pay room.1 room.2 (step_bound pr room.1 (ok P pr cheap) n)

end Grow

theorem grow {r k : ℕ} {a b : ℝ} (rk : r ≤ k) (lt : a < b) (fb : floorAt r b) :
    floorAt k a := by
  induction k, rk using Nat.le_induction generalizing a with
  | base =>
    obtain ⟨γ,gp,ev⟩ := fb
    refine ⟨γ,gp,?_⟩
    filter_upwards [ev] with h ok
    exact fun P pr cheap n => lt.le.trans (ok P pr cheap n)
  | succ k _ ih =>
    obtain ⟨c,ac,cb⟩ := exists_between lt
    exact Grow.step ac (ih cb)

theorem front {r : ℕ} {a b : ℝ} (rp : 1 ≤ r) (lt : a < b) (fb : floorAt r b) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ h : ℕ in atTop, ∀ n : ℕ, Odd n → H n = h →
      ∀ P, Good P → weight P ≤ ((2:ℝ)^h)^γ → a ≤ legalScore P r n := by
  obtain ⟨γ,gp,ev⟩ := fb
  refine ⟨γ,gp,?_⟩
  filter_upwards [ev,Grow.eventually_room r lt] with h ok room
  intro n odd ht P pr cheap
  exact Grow.pay room.1 room.2
    (Grow.legal_bound (rp.trans room.1.le) room.1 odd ht (ok P pr cheap n))

#print axioms grow
#print axioms front

end
end Budget
