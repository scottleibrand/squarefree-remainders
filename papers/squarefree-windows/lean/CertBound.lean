import CertLucas

/-! A row certifies every large prime at once. A square-divisor prime must
divide the short explicit product eligible for this particular exponent gap. -/
namespace ShiftCertificates

def term (d q j : ℕ) := if j ∣ d then q else 1

def eligible (d : ℕ) := term d 3 6 * term d 5 20 * term d 7 21 *
  term d 11 110 * term d 13 156 * term d 17 136 * term d 23 253 * term d 31 155

def Checked (d : ℕ) := ∀ q : ℕ, q.Prime → q^2 ∣ 2^d-1 → q ∣ eligible d

theorem check {d : ℕ} (bad : ℕ) (ps : List ℕ) (hp : Primes ps)
    (arith : 2^d-1 = ps.prod*bad ∧ cop ps = true ∧ bad ∣ eligible d ^ 5) :
    Checked d := by
  intro q hq hit
  obtain ⟨eq,cop,div⟩ := arith
  by_cases h : q ∣ bad
  · exact hq.dvd_of_dvd_pow (dvd_trans h div)
  have clean := sf ps hp cop
  rw [eq] at hit
  have no := Nat.squarefree_iff_prime_squarefree.mp clean q hq
  have dvd := ((hq.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right hit
  exact (no (by rw [← pow_two];exact dvd)).elim

def Rows (d r : ℕ) : Prop := ∀ i < r, Checked (d+i)

theorem done (d : ℕ) : Rows d 0 := fun _ hi => (Nat.not_lt_zero _ hi).elim

theorem cons {d r : ℕ} (first : Checked d) (tail : Rows (d+1) r) : Rows d (r+1) := by
  intro i hi
  cases i with
  | zero => exact first
  | succ i =>
    rw [show d+i.succ=d+1+i by omega]
    exact tail i (by omega)

theorem join {d r s : ℕ} (left : Rows d r) (right : Rows (d+r) s) : Rows d (r+s) := by
  intro i hi
  by_cases h : i < r
  · exact left i h
  rw [show d+i=d+r+(i-r) by omega]
  exact right (i-r) (by omega)

end ShiftCertificates
