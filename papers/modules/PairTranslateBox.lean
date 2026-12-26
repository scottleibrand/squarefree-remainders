import PairTranslateLaws
import PairTranslateFourth

/-! Every auxiliary integer in (Q,2Q] is coprime to every prime
root being counted. This yields an absolute fourth-moment bound
without a prime density factor. -/
namespace PairEnergy
open Finset
open scoped Classical
noncomputable section
open PairLifts (primes)
variable {Q V Z H X U q v a : ℕ} {n : Quad} {t : ℤ} {L : Finset ℕ} {S : Finset (ℕ × ℕ)}

theorem central (valid : ∀ p ∈ S, PairBox.valid X U V t p.1 p.2)
    (vp : 4 ≤ V) (qp : 0 < Q) (zp : 0 < Z) (short : 8*Z ≤ V)
    (gap : 8*Q^2*(4*Z) < V^2) (tiny : 2*Q ≤ V)
    (fits : 2*U ≤ Q*(4*Z)) (cap : (X/U^2)*Q^2 ≤ Z^3) :
    S.card^4 ≤ 128^4*V^4*Z^6 := by
  let L := Ioc Q (2*Q)
  have aux (l) (m : l ∈ L) : 1 < l ∧ Q < l ∧ l ≤ 2*Q := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp m
    exact ⟨by omega,lo,hi⟩
  have size : L.card = Q := by unfold L;rw [Nat.card_Ioc];omega
  have each (v : ℕ) (m : v ∈ primes V) := slice_bound valid gap tiny fits aux m
  simp only [size] at each
  have h := sum_fourth translated vp (by omega : 2*(4*Z) ≤ V) (fun v => (slice S v).card) each
  rw [← split_slices valid] at h
  exact budget qp zp cap h

#print axioms central
end
end PairEnergy
