import PairPowers

/-! The divisor threshold is uniform in the shift difference h, the
height of the bin and the prime range index i. -/
namespace PairBound
open Finset Filter

structure Ready (k j R : ℕ) : Prop where
  power : R = 2^j
  large : 128 ≤ R
  big : 11*k+17 ≤ j
  tau : tauCap ((R^(72*k+1))^15) R

variable {R k i j : ℕ}

lemma ready (k : ℕ) : ∀ᶠ j : ℕ in atTop, Ready k j (2^j) := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (divisor_cap ((72*k+1)*15))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop 128,
    eventually_ge_atTop (11*k+17)] with j le big top
  have t : j < 2^j := Nat.lt_two_pow_self
  refine ⟨rfl,by omega,top,?_⟩
  rw [← pow_mul]
  exact hL _ (by omega)

lemma wedge_power {a b : ℕ} (rp : 2 ≤ R) (h : a ≤ b) : 2*(R^a)^2 ≤ R^(b*2+1) := by
  rw [pow_succ' R (b*2),← pow_mul]
  exact Nat.mul_le_mul rp (Nat.pow_le_pow_right (by omega) (by omega))

theorem uniform {ι : Type} {p : ι → Point} {S : Finset ι} {h : ℤ}
    (s : Ready k j R) (kp : 2 ≤ k) (lo : 11*k ≤ i) (hi : i ≤ 14*k)
    (box : ∀ t ∈ S, Box R (R^(36*k)) (R^(i+1)) (R^(36*k-2*i)) (p t))
    (inj : simple p S) (nz : h ≠ 0) (small : h.natAbs ≤ R)
    (eq : ∀ t ∈ S, eqn false (p t) = h) :
    S.card ≤ R^(22*k+13) := by
  have large := s.large
  have sc := scale_range (by omega : 4 ≤ R) kp lo hi
  have z (a : ℕ) (ha : a ≤ 36*k) : 2*(R^a)^2 ≤ R^(72*k+1) := by
    rw [show 72*k+1 = 36*k*2+1 by omega]
    exact wedge_power (by omega) ha
  have exp : R^gridPower k i = 2^(j*gridPower k i) := by rw [s.power,pow_mul]
  have le : h.natAbs ≤ R^(72*k+1) :=
    small.trans (Nat.le_self_pow (by omega : 72*k+1 ≠ 0) R)
  have a := points_bound sc box inj (z _ (by omega)) (z _ (by omega))
    nz le eq s.tau exp (width_choice R k i)
  have g := grid_cost (by omega : 0 < R) lo
  exact a.trans (point_cost s.large ((log_cost s.big lo).trans_eq s.power.symm) g.1 g.2)

end PairBound
