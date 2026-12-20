import PairSum
import CoverTail

/-! A prime list of product below R^(12k) costs o(j) extra
positions, uniformly in n. Formulate the surviving-fraction hypothesis
so that either reciprocal orders or the periodic envelope can supply it. -/
namespace ShiftGap.Rankin
open Finset Real PairBound Filter Branch
open scoped Classical
noncomputable section

variable {k j n : ℕ} {γ : ℝ}

def margin (G : Family) (P₀ : ℕ → Prop) (γ : ℝ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ n, j ≤ length n → P₀ n →
    ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → (∀ q ∈ s, G q) → P s < n →
      (j:ℝ)*γ ≤ (untouched powers j n s).card + (s.card:ℝ)

lemma list_cost (kp : 2 ≤ k) (gp : 0 < γ) :
    ∀ᶠ j : ℕ in atTop, ∀ s : Finset ℕ, (∀ q ∈ s, Allowed q) → P s < (2^j)^(12*k) →
    (s.card:ℝ) ≤ j*(γ/4) := by
  obtain ⟨a,h⟩ := exists_nat_gt (96*(k:ℝ)/γ)
  have t := (div_lt_iff₀ gp).mp h
  have ap : 0 < (a:ℝ) := lt_trans (by positivity) h
  filter_upwards [eventually_ge_atTop (a*2^a)] with j big
  intro s hs low
  rw [← pow_mul,mul_comm j] at low
  have b := few (a:=a) (j:=12*k*j) (big.trans (Nat.le_mul_of_pos_left _ (by positivity))) hs low
  have c : (a:ℝ)*s.card < 2*(12*(k:ℝ)*j) := by exact_mod_cast b
  apply le_of_mul_le_mul_left _ ap
  linarith [mul_le_mul_of_nonneg_right t.le (Nat.cast_nonneg (α:=ℝ) j)]

lemma limits (kp : 2 ≤ k) (b : Block k (2^j) n) :
    j ≤ length n ∧ length n ≤ j*(30*k) ∧ (2^j)^(12*k) < n := by
  have p : 0 < (2:ℕ)^j := by positivity
  have sm : 2^j < n := (Nat.le_self_pow (by omega : 30*k-1 ≠ 0) _).trans_lt b.1
  have hi := b.2
  have mid : 2^(length n) ≤ n-1 := Nat.pow_log_le_self _ (by omega)
  rw [← pow_mul] at hi
  exact ⟨Nat.le_log_of_pow_le (by decide) (by omega),
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (mid.trans (by omega)),(Nat.pow_le_pow_right p (by omega : 12*k ≤ 30*k-1)).trans_lt b.1⟩

lemma pass_initial (G : Family) (le : j ≤ length n) :
    (clear powers G j n).card ≤ (passes G (length n) n).card := by
  apply card_le_card
  intro i hi
  obtain ⟨rng,miss⟩ := mem_filter.mp hi
  have l := (mem_range.mp rng).trans_le le
  exact mem_filter.mpr ⟨mem_range.mpr l,legal l,miss⟩

def quota (k : ℕ) (γ : ℝ) := γ/(120*k)

lemma margin_demand {G : Family} {P₀ : ℕ → Prop} (kp : 2 ≤ k) (gp : 0 < γ)
    (ok : margin G P₀ γ) :
    ∀ᶠ j : ℕ in atTop, ∀ n, Block k (2^j) n → P₀ n →
      ((passes G (length n) n).card:ℝ) ≤ (length n:ℝ)*quota k γ →
      demand powers G j ((2^j)^(12*k)) n (γ/2) := by
  filter_upwards [ok,list_cost kp gp] with j reserve cheap
  intro n bn pn low s hs sel tiny
  obtain ⟨a,b,c⟩ := limits kp bn
  have fresh := reserve n a pn s hs sel (tiny.trans c)
  have cost := cheap s hs tiny
  have bound : (length n:ℝ)*quota k γ ≤ (j:ℝ)*(γ/4) := by
    have kpos : 0 < (k:ℝ) := by positivity
    unfold quota
    have top : (length n:ℝ) ≤ j*(30*(k:ℝ)) := by exact_mod_cast b
    apply (mul_le_mul_of_nonneg_right top (by positivity : 0 ≤ γ/(120*k))).trans
    exact le_of_eq (by field_simp;ring)
  have m := (Nat.cast_le.mpr (pass_initial G a)).trans (low.trans bound)
  linarith

end
end ShiftGap.Rankin
