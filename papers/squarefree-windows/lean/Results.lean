import Records
import Rigidity
import Witnesses

/-! Upper bounds for A377587, and exact costs for finite square covers.
    The two optimizations use different variables. -/
open ShiftGap Finset

namespace CloseRecords

theorem bounds :
    (waiting 18 (A 18) ∧ A 18 ≤ 223017588458225161538135083) ∧
    (waiting 19 (A 19) ∧ A 19 ≤ 458131698095400953288132771) :=
  ⟨⟨attained run18, result18.1⟩, ⟨attained run19, result19.1⟩⟩

#print axioms bounds
end CloseRecords

namespace SquareCost

def Exact (k c : ℕ) : Prop := Possible k c ∧
    ∀ n (s : Finset ℕ), 2^k < n → Odd n → (∀ p ∈ s, Allowed p) → covers s n k → c ≤ s.card

private theorem byCapacity {k c : ℕ} (h : Possible k c)
    (len : k ≤ 66) (calcBound : c + allowance k ≤ k) : Exact k c := by
  refine ⟨h, ?_⟩
  intro n s _ _ good cov
  have := capacity len good cov
  omega

theorem table :
    Exact 60 47 ∧ Exact 61 47 ∧ Exact 62 47 ∧ Exact 63 48 ∧
    Exact 64 49 ∧ Exact 65 49 ∧ Exact 66 50 := by
  have sixty := byCapacity example60 (by decide) (by decide)
  have nextStep : Exact 61 47 := by
    refine ⟨example61, ?_⟩
    intro n s legal odd good cov
    apply sixty.2 n s (lt_trans (by decide : 2^60 < (2:ℕ)^61) legal) odd good
    exact fun j hj => cov j (Icc_subset_Icc le_rfl (by decide : 60 ≤ 61) hj)
  exact ⟨sixty, nextStep,
         byCapacity example62 (by decide) (by decide),
         byCapacity example63 (by decide) (by decide),
         ⟨example64, fun _ _ _ _ good cov => need49 good cov⟩,
         byCapacity example65 (by decide) (by decide),
         byCapacity example66 (by decide) (by decide)⟩

theorem phases {n : ℕ} {s : Finset ℕ} (good : ∀ p ∈ s, Allowed p)
    (small : s.card ≤ 47) (cov : covers s n 62) :
    n % 225 = 29 ∨ n % 225 = 202 := by
  exact Rigid.rigid good small (fun i hi => cov (1+i) (mem_Icc.mpr ⟨by omega, by omega⟩))

#print axioms table
#print axioms phases
end SquareCost
