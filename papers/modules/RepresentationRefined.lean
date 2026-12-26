import RepresentationLimit

namespace Representation
open Finset Real Filter Spread Spread.Binary ShiftGap ShiftGap.Rankin ShiftGap.Orders PairBound
open scoped Classical
noncomputable section
variable {q r m k j B D L n a b R T X : ℕ} {δ η ε C : ℝ} {S : Finset ℕ} {w : List ℕ}

theorem refined : refinedClaim := by
  obtain ⟨r,_,tail⟩ := tails
  refine ⟨r+1,Nat.succ_pos _,?_,?_⟩
  · intro η hp
    have dp : 0 < η/24 := by positivity
    obtain ⟨D,hD⟩ := tail _ dp
    refine ⟨D,fun B big T per => ?_⟩
    rintro (_|m) le
    · omega
    intro n odd
    exact (tail_error hD (Nat.succ_le_succ_iff.mp le) dp big per odd).trans_eq (by ring)
  rintro (_|m) le
  · omega
  intro η hp
  have dp : 0 < η/36 := by positivity
  obtain ⟨D,hD⟩ := tail _ dp
  have many := Nat.succ_le_succ_iff.mp le
  refine negligible_of_global (fun ε ep =>
    (deviations (hD D le_rfl) many dp (common_cycle D) ep).mono ?_)
  rintro n ⟨odd,bad⟩
  refine ⟨odd,?_⟩
  have bound := tail_error hD many dp le_rfl (common_cycle D) odd
  linarith only [bad,bound,abs_sub_le (actual (m+1) n)
    (model D (modulus D).totient (m+1) n) (limitModel (m+1) n)]

end
end Representation
