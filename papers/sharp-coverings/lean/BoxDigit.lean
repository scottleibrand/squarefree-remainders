import BoxSlope
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace Protected
open Real Finset
noncomputable section

/-- One prime axis. Index 0 is the least significant digit. -/
structure Axis where
  bans : ℕ → Finset ℕ
  cost : ℕ

def Legal (A : Axis) (p : ℕ) : Prop :=
  (∀ i, A.bans i ⊆ range p ∧ (A.bans i).card < p) ∧
  ∀ k, ∑ i ∈ range k, (A.bans i).card ≤ A.cost

def mass (p : ℕ) (A : Axis) (k : ℕ) : ℝ :=
  ∏ i ∈ range k, ((p - (A.bans i).card : ℕ):ℝ)⁻¹

def factor (s : ℝ) (p k : ℕ) := exp (s * log p) ^ k
def offset (b s : ℝ) (p : ℕ) (A : Axis) := exp (-s * price b p * A.cost)

@[simp] lemma mass_zero (p : ℕ) (A : Axis) : mass p A 0 = 1 := by simp [mass]
@[simp] lemma factor_zero (s : ℝ) (p : ℕ) : factor s p 0 = 1 := by simp [factor]

lemma mass_pos (p : ℕ) (A : Axis) (k : ℕ) : 0 ≤ mass p A k := by
  exact prod_nonneg (fun _ _ => by positivity)

lemma mass_succ (p : ℕ) (A : Axis) (k : ℕ) :
    mass p A (k+1) = mass p A k * ((p-(A.bans k).card:ℕ):ℝ)⁻¹ := prod_range_succ _ _

lemma mass_anti (p : ℕ) (A : Axis) : Antitone (mass p A) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [mass_succ]
  refine mul_le_of_le_one_right (mass_pos ..) ?_
  rcases Nat.eq_zero_or_pos (p-(A.bans k).card) with h|h
  · simp [h]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h)

lemma mass_le (p : ℕ) (A : Axis) (k : ℕ) : mass p A k ≤ 1 :=
  (mass_anti p A (Nat.zero_le k)).trans_eq (mass_zero p A)

lemma factor_pos (s : ℝ) (p k : ℕ) : 0 < factor s p k := by
  unfold factor
  positivity

lemma offset_pos (b s : ℝ) (p : ℕ) (A : Axis) : 0 < offset b s p A := exp_pos _

lemma offset_le {b s : ℝ} (hb : Budget b) (hs : 0 < s) (p : ℕ) (A : Axis) :
    offset b s p A ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (hb.cost_pos p).le)
    (Nat.cast_nonneg _))

lemma factor_two (s : ℝ) (p k : ℕ) : factor (2*s) p k = factor s p k ^ 2 := by
  unfold factor
  rw [show 2*s*log p = s*log p+s*log p by ring,exp_add,mul_pow,sq]

lemma offset_two (b s : ℝ) (p : ℕ) (A : Axis) :
    offset b (2*s) p A = offset b s p A ^ 2 := by
  rw [offset,offset,sq,←exp_add]
  congr 1
  ring

/-- The budget may include unused digits beyond the prefix. -/
theorem prefix_cap {p : ℕ} {A : Axis} (hp : 1 < p) (ha : Legal A p)
    {b s : ℝ} (hb : Budget b) (hs : 0 < s) (k : ℕ) :
    factor s p k * mass p A k * offset b s p A ≤ rate (price b p) s p ^ k := by
  have e : offset b s p A ≤ ∏ i ∈ range k, exp (-s * price b p * (A.bans i).card) := by
    rw [offset,← Real.exp_sum,←mul_sum,←Nat.cast_sum]
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (ha.2 k))
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (hb.cost_pos p).le))
  refine (mul_le_mul_of_nonneg_left e (mul_nonneg (factor_pos ..).le (mass_pos ..))).trans ?_
  have a := Finset.prod_le_prod₀ (s := range k)
    (f := fun i => exp (s * log p) * ((p-(A.bans i).card:ℕ):ℝ)⁻¹ *
      exp (-s * price b p * (A.bans i).card))
    (g := fun _ => rate (price b p) s p)
    (fun _ _ => by positivity)
    (fun i _ => one_digit hp (ha.1 i).2 (price b p) s)
  simpa only [prod_mul_distrib,prod_const,card_range,factor,mass] using a

#print axioms prefix_cap
end
end Protected
