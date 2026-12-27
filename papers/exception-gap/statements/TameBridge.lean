import TameSpecial
import SplitSharper

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment Orders Protected.Moment.Tame
open scoped Classical
noncomputable section
variable {p q t j : ℕ} {S : Finset ℕ}

open PairBound Law.Far

theorem sparse_low (u : Sparse exceptionalCount) : LowCost := by
  intro zero ε ep
  apply sublinear_of_discount _ ep
  intro δ dp
  filter_upwards [patterns (sparse_equiv.mpr u) δ dp] with z q
  obtain ⟨η,w,pos,cheap,b⟩ := q
  obtain ⟨s,n,hs,billBound,fracBound⟩ := priced_pattern zero pos b
  exact ⟨s,n,hs,billBound,(mul_le_mul_of_nonneg_right fracBound
    (mul_nonneg (by norm_num) (log_natCast_nonneg z))).trans cheap⟩

theorem gap_sparse (u : Sparse exceptionalCount) :
    (0 < θ ∧ ∀ β : ℝ, 5/8 < β → globalCount failure β) ∨
    (θ = 0 ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ε < 1 → ∀ᶠ X : ℕ in atTop,
      ∀ b r : ℕ, b+r ≤ X → (X:ℝ)^δ ≤ r →
       (r:ℝ)^(1-ε) ≤ (((Ioc b (b+r)).filter failure).card:ℝ)) :=
  count_gap_sharp (sparse_low u)

theorem iff_sparse (u : Sparse exceptionalCount) : saving ↔ 0 < θ :=
  saving_iff_of_cost (sparse_low u)

theorem required_sparse (u : Sparse exceptionalCount) (truth : eventually_representable) :
    0 < θ := required_of_cost (sparse_low u) truth

#print axioms sparse_low
#print axioms gap_sparse
#print axioms iff_sparse
#print axioms required_sparse
end
end ShiftGap.Price.Shortlist
