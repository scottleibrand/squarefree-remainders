import PriceScale

/-! Translate the dyadic block estimate to a counting estimate for all endpoints. -/
namespace ShiftGap.Price
open Finset Real Branch Filter Early
open scoped Classical Topology
noncomputable section

variable {s Q A F : Finset ℕ} {n m X T L B q j r d : ℕ} {ε δ β C : ℝ}

open PairBound Law.Far


lemma cumulative (bp : 0 < β) (h : localBound β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (S : Finset ℕ), (∀ n ∈ S, n ≤ (2:ℕ)^j) →
      (∀ n ∈ S, failure n) → (S.card:ℝ) ≤ C*size j β := by
  obtain ⟨D,dp,good⟩ := h
  obtain ⟨J,hJ⟩ := eventually_atTop.mp good
  let C := ((2:ℝ)^J+1)+D/((2:ℝ)^β-1)
  have z := sub_pos.mpr (one_lt_rpow (show (1:ℝ) < 2 by norm_num) bp)
  have cp : 0 < C := by unfold C;positivity
  have pay : D ≤ C*((2:ℝ)^β-1) :=
    (div_le_iff₀ z).mp (le_add_of_nonneg_left (by positivity))
  have small (j : ℕ) (hj : j ≤ J) (S : Finset ℕ) (up : ∀ n ∈ S, n ≤ 2^j) :
      (S.card:ℝ) ≤ C*size j β := by
    have sub : S ⊆ range (2^J+1) := fun n h =>
      mem_range.mpr (Nat.lt_succ_of_le ((up n h).trans (Nat.pow_le_pow_right (by decide) hj)))
    have card := card_le_card sub
    rw [card_range] at card
    exact (le_trans (by exact_mod_cast card : (S.card:ℝ) ≤ (2:ℝ)^J+1)
      (le_add_of_nonneg_right (by positivity : 0 ≤ D/((2:ℝ)^β-1)))).trans
        (le_mul_of_one_le_right cp.le (size_one _ bp.le))
  refine ⟨C,cp,?_⟩
  intro j
  induction j with
  | zero => exact fun S up _ => small _ (Nat.zero_le _) S up
  | succ j ih =>
    intro S up prop
    rcases le_or_gt (j+1) J with hj|hj
    · exact small _ hj S up
    let A := S.filter (fun n => n ≤ 2^j)
    let B := S.filter (fun n => ¬ n ≤ 2^j)
    have left := ih A (fun n h => (mem_filter.mp h).2) (fun n h => prop n (mem_filter.mp h).1)
    have sub : B ⊆ (Ioc (2^j) (2^(j+1))).filter failure := by
      intro n hn
      obtain ⟨g,u⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_not_ge u,up n g⟩,prop n g⟩
    have right : (B.card:ℝ) ≤ D*size j β :=
      (Nat.cast_le.mpr (card_le_card sub)).trans (hJ j (by omega))
    have c : S.card = A.card + B.card := (card_filter_add_card_filter_not ..).symm
    rw [c,Nat.cast_add,size_succ]
    linarith [mul_le_mul_of_nonneg_right pay (size_pos j β).le]

lemma global_iff (bp : 0 < β) : globalCount failure β ↔ localBound β := by
  constructor
  · rintro ⟨C,cp,bound⟩
    refine ⟨C*(2:ℝ)^β,by positivity,Eventually.of_forall fun L => ?_⟩
    have h := bound (2^(L+1)) (by positivity) ((Ioc (2^L) (2^(L+1))).filter failure)
      (fun _ h => (mem_Ioc.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    change (exceptions L (2^(L+1)):ℝ) ≤ C*size (L+1) β at h
    rwa [size_succ,← mul_assoc] at h
  intro h
  obtain ⟨C,cp,bound⟩ := cumulative bp h
  refine ⟨C*(2:ℝ)^β,by positivity,?_⟩
  intro X xp S up prop
  let j := Nat.log 2 X
  have lo : (2:ℝ)^j ≤ X := by exact_mod_cast (Nat.pow_log_le_self 2 xp.ne')
  have hi : X < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) X
  apply (bound (j+1) S (fun n hn => (up n hn).trans hi.le) prop).trans
  rw [size_succ,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) lo bp.le) (by positivity)

theorem criterion (h : 28/43 < β) : globalCount failure β ↔ decay (1-β) :=
  (global_iff (by linarith : 0 < β)).trans (local_iff h)

end
end ShiftGap.Price
