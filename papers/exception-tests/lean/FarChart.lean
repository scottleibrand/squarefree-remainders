import FarRows

/-! An interface to short modular graphs. The elementary version uses ten columns. -/
namespace PairBound.Law.Far
open Finset Real WeightedGap Correlation Filter
open scoped Classical
noncomputable section

variable {P Q A U : Finset ℕ} {p t m k N X b d z T Y : ℕ} {f : Masks} {F G : Test} {B C α : ℝ}
variable {R j q r n n' a c i w l : ℕ} {S H : Finset ℕ}

open Triple
def Chart (R m u v l : ℕ) := ∀ {q : ℕ} {z o : ℤ} {S : Finset ℕ} {x y : ℕ → ℤ},
    q.Prime → R^m ≤ q → ¬(q:ℤ) ∣ z →
    (∀ n ∈ S, 0 ≤ x n ∧ (x n).natAbs ≤ R^u) →
    (∀ n ∈ S, (y n).natAbs ≤ R^v) → Set.InjOn x ↑S →
    (∀ n ∈ S, (↑(q^2:ℕ):ℤ) ∣ (o+x n)^2*y n-z) →
    S.card ≤ R^(l+2)

def Method (T Y R : ℕ) := ∀ (m i : ℕ), Y-T ≤ m → m ≤ i → i ≤ T → Y+1 < m+i →
  ∃ u l : ℕ, u ≤ i ∧ i+m+l ≤ Y+u+1 ∧ Chart R m u (Y+T-2*i) l

theorem elementary (s : Grid T Y R) (ok : 28*T ≤ 15*Y) (big : (10:ℕ).factorial ≤ R)
    (tau : cap 5 (R^(Y+T)) R) : Method T Y R := by
  intro m i lo mi hi gt
  let u := m+i-(Y+1)
  have h := s.gap
  have pos := s.rp
  have rp := s.one
  refine ⟨u,0,by unfold u;omega,by unfold u;omega,?_⟩
  intro q z o S x y pr ql unit rx ry inj con
  have uq : R^u < q := (Nat.pow_lt_pow_right (by omega) (show u < m by unfold u;omega)).trans_le ql
  have save : Triple.cost 4 (R^u) (R^(Y+T-2*i)) < (q^2)^4 := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left ql 2) 4)
    change (10:ℕ).factorial*((R^u)^21*(R^(Y+T-2*i))^6) < _
    apply (Nat.mul_le_mul_right _ (show (10:ℕ).factorial ≤ R^1 by simpa using big)).trans_lt
    simp only [← pow_mul,← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by unfold u;omega)
  apply (inverse_square pr (dvd_pow_self q (by decide : 2 ≠ 0)) unit rx ry uq inj con save rp
    (by positivity : 0 < R^(Y+T)) (Nat.pow_le_pow_right rp (by unfold u;omega))
    (Nat.pow_le_pow_right rp (by omega)) tau).trans
  rw [bill,show (5+2)^2*(2*R) = 98*R by ring]
  exact (Nat.mul_le_mul_right R (by omega : 98 ≤ R)).trans_eq (sq R).symm

structure Zone (T Y R m i q r : ℕ) : Prop where
  lo : Y-T ≤ m
  mid : m ≤ i
  hi : i ≤ T
  ql : R^m ≤ q
  qh : q ≤ R^(m+1)
  rl : R^i ≤ r
  rh : r ≤ R^(i+1)

theorem levels (s : Grid T Y R) (h : Joint T Y R n a b q r) (order : q ≤ r) :
    Zone T Y R (Nat.log R q) (Nat.log R r) q r := by
  have := s.rp
  have rp : 1 < R := by omega
  have il := Nat.pow_log_le_self R h.right.prime.ne_zero
  exact ⟨Nat.le_log_of_pow_le rp h.left.large.le,Nat.log_mono_right order,
    (Nat.pow_le_pow_iff_right rp).mp (il.trans h.right.small),
    Nat.pow_log_le_self R h.left.prime.ne_zero,(Nat.lt_pow_succ_log_self rp _).le,
    il,(Nat.lt_pow_succ_log_self rp _).le⟩

end
end PairBound.Law.Far
