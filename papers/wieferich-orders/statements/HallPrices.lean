import CoordinateHall

/-! Sum the coordinate inequalities at multiple cutoffs. Each supplier
is counted only at cutoffs up to its largest prime factor. -/
namespace FuturePair.CoordinateHall
open Finset ShiftGap Strip Envelope
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def rebate (T : Finset ℕ) (inc : ℕ → ℕ) (q : ℕ) : ℕ :=
  ∑ j ∈ T, if j ≤ q then inc j else 0

theorem prices {s Q : Finset ℕ} {n B : ℕ} (hs : Good s) (hc : minimal s n)
    (spec : ∀ q, q ∈ Q ↔ q.Prime ∧ B ≤ q ∧ (active s q).Nonempty)
    (T : Finset ℕ) (inc : ℕ → ℕ) (lo : ∀ j ∈ T, B ≤ j) :
    (∑ q ∈ Q, rebate T inc q * (q-2)) ≤ ∑ p ∈ special s, rebate T inc (peak p) := by
  simp only [rebate,sum_mul]
  rw [sum_comm,sum_comm (s:=special s)]
  refine sum_le_sum fun j hj => ?_
  let P := Q.filter fun q => j ≤ q
  have h : (∑ q ∈ P, (q-2)) ≤ ((special s).filter fun p => j ≤ peak p).card := by
    rcases P.eq_empty_or_nonempty with nil|pos
    · simp [nil]
    have sp : ∀ q, q ∈ P ↔ q.Prime ∧ j ≤ q ∧ (active s q).Nonempty := by
      intro q
      rw [show P = _ from rfl,mem_filter,spec]
      have := lo j hj
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,this.trans h.2.1,h.2.2⟩,h.2.1⟩⟩
    exact le_trans (Nat.le_add_left _ 1) (tail hs hc j pos sp)
  have v := Nat.mul_le_mul_left (inc j) h
  rw [mul_sum,mul_comm (inc j) (card _),← smul_eq_mul,← sum_const] at v
  simpa only [P,sum_filter,ite_mul,zero_mul] using v

/-- A displayed coprime component may be discarded without even proving
that it is prime. Every large prime square must stay in the remainder. -/
theorem discard {u v p B : ℕ} (hp : p.Prime) (cut : B ≤ p)
    (pos : 0 < u) (small : u < B^2) (cp : u.Coprime v)
    (dv : p^2 ∣ u*v) : p^2 ∣ v := by
  by_cases h : p ∣ u
  · have sub := (Nat.Coprime.of_dvd_left h cp).pow_left 2
    have le := Nat.le_of_dvd pos (sub.dvd_of_dvd_mul_left (Nat.mul_comm u v ▸ dv))
    exact (small.not_ge ((Nat.pow_le_pow_left cut 2).trans le)).elim
  exact ((hp.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_left dv

#print axioms prices
#print axioms discard
end
end FuturePair.CoordinateHall
