import HoleTheorem
/-! Why a fixed bit cost cannot disprove all abstract covers. -/
namespace FuturePair.Cooperate
open Finset
set_option maxHeartbeats 1200000

/-- Labelled rows of period d dividing L have a complementary divisor L/d.
    The argument allows repeated labels up to a common multiplicity c. -/
theorem complementary {s : Finset ℕ} {period : ℕ → ℕ} {N c L : ℕ}
    (large : ∀ p ∈ s, N ≤ period p)
    (mult : ∀ d, (s.filter fun p => period p = d).card ≤ c)
    (pos : 0 < L) (np : 0 < N) :
    N*(s.filter fun p => period p ∣ L).card ≤ c*L := by
  let A := range (L/N)
  let part (i : ℕ) := s.filter fun p => period p = L/(i+1)
  have sub : (s.filter fun p => period p ∣ L) ⊆ A.biUnion part := by
    intro p h
    obtain ⟨hp,dvd⟩ := mem_filter.mp h
    obtain ⟨q,eq⟩ := dvd
    have qp : 0 < q := by
      by_contra! hq
      rw [show q=0 by omega,mul_zero] at eq
      omega
    have bound : q ≤ L/N := (Nat.le_div_iff_mul_le np).mpr
      (by rw [eq,mul_comm]; exact Nat.mul_le_mul_right _ (large p hp))
    refine mem_biUnion.mpr ⟨q-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hp,?_⟩⟩
    rw [Nat.sub_add_cancel qp,eq,Nat.mul_div_cancel _ qp]
  have cost : (A.biUnion part).card ≤ (L/N)*c := by
    apply card_biUnion_le.trans
    simpa [A] using sum_le_sum (s:=A) (fun i _ => mult (L/(i+1)))
  apply (Nat.mul_le_mul_left N ((card_le_card sub).trans cost)).trans
  rw [← mul_assoc,mul_comm _ c]
  exact Nat.mul_le_mul_left c (Nat.mul_div_le L N)

theorem spare {s : Finset ℕ} {period : ℕ → ℕ} {N c L b : ℕ}
    (large : ∀ p ∈ s, N ≤ period p)
    (mult : ∀ d, (s.filter fun p => period p = d).card ≤ c)
    (pos : 0 < L) (np : 0 < N) (room : 4*b*c ≤ N) :
    4*b*(s.filter fun p => period p ∣ L).card ≤ L := by
  apply Nat.le_of_mul_le_mul_left _ np
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left (4*b) (complementary large mult pos np)).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ room
#print axioms complementary
#print axioms spare
end FuturePair.Cooperate
