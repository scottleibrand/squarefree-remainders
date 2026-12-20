import AtomAnswer
import AtomPrimeQuestion
import Mathlib.NumberTheory.SumPrimeReciprocals
import OrderLift

namespace LocalLaw
open Finset Filter Real Spread ShiftGap Representation
open scoped Classical Topology
noncomputable section
variable {B D N M W T X p q k r a b i n : ℕ} {z v ε δ η τ C : ℝ} {S J U V : Finset ℕ}
  {f g h : ℕ → ℝ} {A : ℕ → Finset ℕ}

/-! A finite partial summation inequality. Compare the raw prefix counts
first. A fixed slack covers the finite exceptional initial interval. -/

lemma prefix_abel (f : ℕ → ℝ) (hzero : f 0 = 0) (cp : 0 ≤ C)
    (bd : ∀ L : ℕ, ∑ i ∈ range L, f i ≤ C) (L : ℕ) :
    ∑ i ∈ range L, f i / (i : ℝ) ≤ C := by
  suffices aux : ∀ n : ℕ, 0 < n →
      ∑ i ∈ range n, f i / (i:ℝ) ≤ C + ((∑ i ∈ range n, f i) - C) / (n:ℝ) by
    by_cases lp : 0 < L
    · exact (aux _ lp).trans (add_le_of_nonpos_right
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bd L)) (by positivity)))
    simp [show L = 0 by omega,cp]
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [hzero]
  | succ n hn ih =>
    rw [sum_range_succ,sum_range_succ]
    refine (add_le_add ih le_rfl).trans ?_
    rw [add_assoc, ← add_div, sub_add_eq_add_sub]
    have h := bd (n+1)
    rw [sum_range_succ] at h
    have np : (0:ℝ) < n := by positivity
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ np (by positivity)]
    push_cast
    nlinarith

def qualifies (p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ¬ (2^(p-1) ≡ 1 [MOD p^2])

def proportion (x : ℕ) : ℝ :=
  (((Icc 0 x).filter qualifies).card:ℝ)/(x.primeCounting:ℝ)

def countDiff (c : ℝ) (p : ℕ) : ℝ :=
  c * (if p.Prime then 1 else 0) - (if qualifies p then 1 else 0)

lemma counts (c : ℝ) (n : ℕ) :
    ∑ p ∈ range (n+1), countDiff c p =
    c * n.primeCounting - (((Icc 0 n).filter qualifies).card:ℝ) := by
  have eq : range (n+1) = Icc 0 n := by ext i;simp
  rw [eq]
  simp only [countDiff,sum_sub_distrib,← mul_sum,sum_boole,
    ← Nat.primesLE_eq_filter_Icc_zero,Nat.primesLE_card_eq_primeCounting]

end
end LocalLaw
