import PairDyadAssign
import Mathlib.Data.Nat.Factorization.Basic

/-! The primes dividing the nonzero shift cost only a logarithmic
factor, even if the shift varies all the way up to X. -/
namespace PairDyad
open Finset Real
open scoped Classical
noncomputable section

def levels (X : ℕ) := Nat.log 2 X + 1
def clean (t : ℤ) (p : ℕ × ℕ) := (¬p.1 ∣ t.natAbs) ∧ (¬p.2 ∣ t.natAbs)

variable {β : ℝ} {X : ℕ} {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {t : ℤ}

theorem factor_count (tn : t ≠ 0) (tx : t.natAbs ≤ X) :
    t.natAbs.primeFactors.card ≤ levels X := by
  have pp : 0 < t.natAbs := Int.natAbs_pos.mpr tn
  have h : 2 ^ t.natAbs.primeFactors.card ≤ X := by
    calc
      _ = ∏ _p ∈ t.natAbs.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ t.natAbs.primeFactors, p :=
        prod_le_prod fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ t.natAbs := Nat.le_of_dvd pp (Nat.prod_primeFactors_dvd _)
      _ ≤ X := tx
  exact (Nat.le_log_of_pow_le (by decide) h).trans (Nat.le_succ _)

theorem bad_count (tn : t ≠ 0) (tx : t.natAbs ≤ X)
    (ad : ∀ p ∈ S, Admissible β X t p) (bad : ∀ p ∈ S, ¬clean t p) :
    (S.card:ℝ) ≤ 2*levels X*(X:ℝ)^(1-β) := by
  let M := ⌊(X:ℝ)^(1-β)⌋₊
  let I := Icc 1 M
  let D := t.natAbs.primeFactors
  have sub : S ⊆ D ×ˢ I ∪ I ×ˢ D := by
    intro p hp
    have a := ad p hp
    have hi : p.1 ≤ M := Nat.le_floor a.top
    have hu : p.1 ∈ I := mem_Icc.mpr ⟨a.up.pos,hi⟩
    have hv : p.2 ∈ I := mem_Icc.mpr ⟨a.vp.pos,a.ord.le.trans hi⟩
    have nz : t.natAbs ≠ 0 := (Int.natAbs_pos.mpr tn).ne'
    by_cases dv : p.1 ∣ t.natAbs
    · exact mem_union.mpr (.inl (mem_product.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨a.up,dv,nz⟩,hv⟩))
    have dv' : p.2 ∣ t.natAbs := by
      by_contra no
      exact bad p hp ⟨dv,no⟩
    exact mem_union.mpr (.inr (mem_product.mpr
      ⟨hu,Nat.mem_primeFactors.mpr ⟨a.vp,dv',nz⟩⟩))
  have ic : I.card = M := by simp [I]
  have bound : S.card ≤ 2*levels X*M := by
    apply le_trans (card_le_card sub) ((card_union_le _ _).trans _)
    rw [card_product,card_product,ic,mul_comm M,← two_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (factor_count tn tx))
  exact (Nat.cast_le (α:=ℝ) |>.mpr bound).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))

end
end PairDyad
