import FarHalf

/-! Moving a finite block including the zeroth power up one exponent preserves the odd-prime conditions. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open ShiftGap Early Runs
open scoped Topology
variable {L M : ℕ} {ε : ℝ} {D E : Record}


theorem rotate_at (pr : Primes P) (two : 2 ∈ P) (hj : j ∈ H) (small : j < 4)
    (ps : ∀ i < L, 2^(b+i) ∈ H) (eq : c*2^b=2)
    (cop : ∀ p, p.Prime → 2 < p → c.Coprime (p^2))
    (u : matches' b L D E) :
    2*ideal 2 (mask 1 H) P (after (oneClass j b L) D) =
      ideal 2 (mask 1 (cuts L)) P (after (score L) E) := by
  induction P using induction_on_max generalizing D E with
  | empty => simp at two
  | insert p P top ih =>
    have pp := pr p (mem_insert_self ..)
    have sub := pr.sub (subset_insert p P)
    rcases mem_insert.mp two with rfl|member
    · have e : P = ∅ := eq_empty_iff_forall_notMem.mpr fun q h =>
        (top q h).not_ge (sub q h).two_le
      rw [e,show insert 2 (∅:Finset ℕ) = {2} from rfl,one_base u.1 ps hj small,odd_base u.2.1]
      have same : (∀ i < L, shown D (2^(b+i))) ↔ ∀ i < L, shown E (2^(1+i)) :=
        forall_congr' fun i => forall_congr' fun hi => u.2.2 i hi
      simp only [same]
      ring
    have gt := top 2 member
    have unit := cop p pp gt
    rw [full pp ((mask_valid 1 H pr).2 p (mem_insert_self ..)) top,
      full pp ((mask_valid 1 (cuts L) pr).2 p (mem_insert_self ..)) top,
      ← mul_div_assoc,mul_sum c unit (fun t =>
        ideal 2 (mask 1 (cuts L)) P (fun s => after (score L) E (draw (mask 1 (cuts L)) p t s))),
      Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro t ht
    rw [joined,joined]
    exact ih sub member (rotate u ps eq pp gt unit (mem_range.mp ht))

theorem rotated (tp : 2 ≤ T) (hj : j ∈ H) (small : j < 4)
    (ps : ∀ i < L, 2^(b+i) ∈ H) (eq : c*2^b=2)
    (cop : ∀ p, p.Prime → 2 < p → c.Coprime (p^2)) :
    ideal 2 (mask 1 H) (primes T) (oneClass j b L) = forecast L T/2 := by
  have ok : matches' b L ∅ ∅ := by simp [matches',clear,shown]
  have a (F : Test) : after F ∅ = F := by funext s;simp [after]
  have e := rotate_at (primes_ok T) (covers tp 2 Nat.prime_two le_rfl) hj small ps eq cop ok
  rw [a,a] at e
  unfold forecast
  linarith

end
end PairBound.Law.Far
