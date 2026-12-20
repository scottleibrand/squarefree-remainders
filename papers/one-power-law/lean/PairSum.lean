import PairWindows

/-! Cover [0,X] by overlapping blocks. Geometric growth absorbs
the sum over the blocks without a logarithmic loss. -/
namespace PairBound
open Finset Real Filter
open scoped Classical
noncomputable section

variable {k j : ℕ} {D α : ℝ} {P : ℕ → Prop}

def localCount (P : ℕ → Prop) (k j : ℕ) (D : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ n ∈ S, Block k (2^j) n) → (∀ n ∈ S, P n) →
    (S.card:ℝ) ≤ D*((2:ℝ)^j)^(18*k+23)

def globalCount (P : ℕ → Prop) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ), 0 < X → ∀ S : Finset ℕ,
    (∀ n ∈ S, n ≤ X) → (∀ n ∈ S, P n) → (S.card:ℝ) ≤ C*(X:ℝ)^α

lemma block_overlap (kp : 2 ≤ k) (big : 30*k ≤ j) :
    ((2:ℕ)^(j+1))^(30*k-1) ≤ ((2:ℕ)^j)^(30*k) := by
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have e : (j+1)*(30*k-1)+(j+1) = (j+1)*(30*k) := by
    rw [← Nat.mul_succ,show (30*k-1).succ=30*k by omega]
  nlinarith

lemma cumulative (kp : 2 ≤ k) (dp : 0 < D)
    (good : ∀ᶠ j in atTop, localCount P k j D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (S : Finset ℕ), (∀ n ∈ S, n ≤ (2^j)^(30*k)) →
      (∀ n ∈ S, P n) → (S.card:ℝ) ≤ C*((2:ℝ)^j)^(18*k+23) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (good.and (eventually_ge_atTop (30*k)))
  let C := (((2:ℝ)^J)^(30*k)+1)+2*D
  have cp : 0 < C := by unfold C;positivity
  have big : 2*D ≤ C := le_add_of_nonneg_left (by positivity)
  have small (j : ℕ) (hj : j ≤ J) (S : Finset ℕ) (up : ∀ n ∈ S, n ≤ (2^j)^(30*k)) :
      (S.card:ℝ) ≤ C*((2:ℝ)^j)^(18*k+23) := by
    have sub : S ⊆ range ((2^J)^(30*k)+1) := fun n h =>
      mem_range.mpr (Nat.lt_succ_of_le ((up n h).trans
        (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hj) _)))
    have card := card_le_card sub
    rw [card_range] at card
    apply le_trans (b:=C) _ (le_mul_of_one_le_right cp.le (one_le_pow₀ (one_le_pow₀ (by norm_num))))
    exact le_trans (by exact_mod_cast card : (S.card:ℝ) ≤ ((2:ℝ)^J)^(30*k)+1)
      (le_add_of_nonneg_right (by positivity))
  refine ⟨C,cp,?_⟩
  intro j
  induction j with
  | zero => exact fun S up _ => small _ (Nat.zero_le _) S up
  | succ j ih =>
    intro S up prop
    rcases le_or_gt (j+1) J with hj|hj
    · exact small _ hj _ up
    let L := S.filter (fun n => n ≤ (2^j)^(30*k))
    let U := S.filter (fun n => ¬ n ≤ (2^j)^(30*k))
    have l := ih L (fun _ h => (mem_filter.mp h).2) (fun n h => prop n (mem_filter.mp h).1)
    have ov := block_overlap kp (hJ j (by omega)).2
    have u := (hJ (j+1) hj.le).1 U (fun n h =>
      ⟨ov.trans_lt (lt_of_not_ge (mem_filter.mp h).2),up n (mem_filter.mp h).1⟩)
      (fun n h => prop n (mem_filter.mp h).1)
    have c : S.card = L.card + U.card := (card_filter_add_card_filter_not ..).symm
    have scale : 2*((2:ℝ)^j)^(18*k+23) ≤ ((2:ℝ)^(j+1))^(18*k+23) := by
      rw [pow_succ' (2:ℝ) j,mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    rw [c,Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left scale cp.le,
      mul_le_mul_of_nonneg_right big (by positivity : 0 ≤ ((2:ℝ)^(j+1))^(18*k+23))]

theorem sum_blocks (kp : 2 ≤ k) (dp : 0 < D)
    (good : ∀ᶠ j in atTop, localCount P k j D) (ap : 0 ≤ α)
    (rate : ((18*k+23:ℕ):ℝ) ≤ ((30*k:ℕ):ℝ)*α) : globalCount P α := by
  obtain ⟨C,cp,hC⟩ := cumulative kp dp good
  refine ⟨C*2^(18*k+23),by positivity,?_⟩
  intro X xp S up prop
  let B := (2:ℕ)^(30*k)
  let j := Nat.log B X
  have bp : 1 < B := Nat.one_lt_pow (by omega) (by decide)
  have t (m : ℕ) : B^m = (2^m)^(30*k) := by
    unfold B
    rw [← pow_mul,← pow_mul,mul_comm]
  have ub : X ≤ (2^(j+1))^(30*k) := by
    rw [← t]
    exact (Nat.lt_pow_succ_log_self bp _).le
  have lb : ((2:ℝ)^j)^(30*k) ≤ X := by
    exact_mod_cast (t j).symm.trans_le (Nat.pow_log_le_self _ xp.ne')
  have base : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have e : ((2:ℝ)^j)^(18*k+23) ≤ (X:ℝ)^α := by
    apply le_trans _ (rpow_le_rpow (by positivity) lb ap)
    have r := rpow_le_rpow_of_exponent_le base rate
    rwa [rpow_natCast,rpow_natCast_mul (by positivity)] at r
  apply (hC (j+1) S (fun n h => (up n h).trans ub) prop).trans
  rw [pow_succ' (2:ℝ) j,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

end
end PairBound
