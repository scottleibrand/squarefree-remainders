import PairStepChoice
import PairStepTop
import PairStepMultiplicity

/-! Finite Stepanov bound. The set may be any subset of the q fixed
points of Frobenius in an arbitrary characteristic-p field. The shift
a need not lie in the prime field. -/
namespace PairStep
open Polynomial Finset

theorem finite_bound {p n S m : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    {s : Finset K} {c b a : K} (nz : c ≠ 0)
    (points : ∀ x ∈ s, x ≠ 0 ∧ x^(p^n) = x ∧ frobSum p n (c*x+b*(x⁻¹)^2) = a)
    (hn : 0 < n) (mp : 0 < m) (mq : m ≤ p^n)
    (room : m * (p^(n-1)+S+3*m) < p^n*S) :
    m*s.card ≤ p^n*S + 2*p^n := by
  have hq : p^n = p^(n-1)*p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have hi : ∀ i < n, p^i ≤ p^(n-1) :=
    fun _ lt => Nat.pow_le_pow_right hp.out.pos (by omega)
  have ip := Nat.pow_pos (n := n-1) hp.out.pos
  have big : 2 ≤ p^n := hp.out.two_le.trans (Nat.le_self_pow hn.ne' _)
  obtain ⟨w, nw, vanish⟩ := choose hq room n c b
  obtain ⟨nonzero, degree⟩ :=
    combine_degree ip hq (numerator_degree hp.out.one_lt hn nz b a) nw
  refine le_trans (count nonzero ?_) degree
  intro x hx
  obtain ⟨ne, fixed, eq⟩ := points x hx
  exact multiplicity ne fixed eq big hq hi mp mq w vanish

#print axioms PairStep.finite_bound
end PairStep
