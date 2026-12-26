import SpreadSparse

/-! One common window works for the full interval above sqrt(X).
The smaller inputs fit inside the final error. -/
namespace Spread.Binary
open Finset Real ShiftGap PairBound
open scoped Classical
noncomputable section
variable {n L r m B X T : ℕ} {A : Finset ℕ} {α D ε : ℝ}

lemma cut (xp : 0 < X) (hp : 0 < T) (lo : 2^(T*(2*width m)) ≤ X) :
    ∃ L ≥ T, X ≤ 2^(budget m*L) ∧ (2^(width m*L))^2 ≤ X := by
  let d := 2*width m
  have dp : 0 < d := Nat.mul_pos (by decide) (width_pos _)
  let L := Nat.log 2 X / d
  have lb : T ≤ L := (Nat.le_div_iff_mul_le dp).mpr (Nat.le_log_of_pow_le (by decide) lo)
  refine ⟨L,lb,?_,?_⟩
  · apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le.trans
    apply Nat.pow_le_pow_right (by decide)
    have sl : Nat.log 2 X + 1 ≤ d*(L+1) := Nat.lt_mul_div_succ _ dp
    calc
      _ ≤ d*(L+1) := sl
      _ ≤ d*(2*L) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by unfold budget d;ring
  rw [← pow_mul,show width m*L*2 = L*d by unfold d;ring]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self _ xp.ne')

lemma first_part (xp : 0 < X) (lo : (2^(width m*L))^2 ≤ X)
    (ap : 1/2 ≤ α) (odd : ∀ n ∈ A, Odd n) :
    size (A.filter (fun n => n ≤ 2^(width m*L))) ≤ (X:ℝ)^α := by
  have sub : (A.filter (fun n => n ≤ 2^(width m*L))) ⊆ Ioc 0 (2^(width m*L)) :=
    fun n h => mem_Ioc.mpr ⟨(odd n (mem_filter.mp h).1).pos,(mem_filter.mp h).2⟩
  have e := size_mono sub
  unfold size at e
  rw [Nat.card_Ioc,Nat.sub_zero] at e
  apply e.trans
  apply le_trans _ (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast xp : (1:ℝ) ≤ X) ap)
  rw [← sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast lo)

theorem rate (p : Plan r m B) (ep : 0 < ε) :
    globalCount (scarce m) (423/709+ε) := by
  let α : ℝ := 423/709+ε
  have ap : 1/2 ≤ α := by unfold α;linarith
  have pos : 0 ≤ α := by linarith
  have one (X : ℕ) (xp : 0 < X) : 1 ≤ (X:ℝ)^α :=
    one_le_rpow (by exact_mod_cast xp) pos
  obtain ⟨D,dp,bd⟩ := Orders.Full.except_spike ep (by norm_num : (1:ℝ)/6400 < 1/3200)
  let T := max (2*m*B) (2^(32*budget m))
  let Y := 2^(T*(2*width m))
  have tp : 0 < T := lt_of_lt_of_le (by positivity) (le_max_right ..)
  refine ⟨(Y:ℝ) + 1 + 16*D,by positivity,?_⟩
  intro X xp A up few
  have odd : ∀ n ∈ A, Odd n := fun n hn => (few n hn).1
  change size A ≤ _ * (X:ℝ)^α
  by_cases bound : Y ≤ X
  · obtain ⟨L,lb,le,limit⟩ := cut xp tp bound
    let U := A.filter (fun n => ¬ n ≤ 2^(width m*L))
    have high : size U ≤ 16*(D*(X:ℝ)^α) :=
      shifted p ((le_max_left ..).trans lb) ((le_max_right ..).trans lb) (bd X xp)
        (fun n hn => up n (mem_filter.mp hn).1) le
        (fun n hn => lt_of_not_ge (mem_filter.mp hn).2)
        (fun n hn => few n (mem_filter.mp hn).1)
    have eq : size A = size (A.filter (fun n => n ≤ 2^(width m*L))) + size U := by
      unfold size U
      rw [← Nat.cast_add,card_filter_add_card_filter_not]
    rw [eq]
    apply (add_le_add (first_part xp limit ap odd) high).trans
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) Y) (zero_le_one.trans (one X xp))]
  have sub : A ⊆ Ioc 0 Y := fun n h => mem_Ioc.mpr ⟨(odd n h).pos,(up n h).trans (le_of_not_ge bound)⟩
  refine (size_mono sub).trans ?_
  rw [size,Nat.card_Ioc,Nat.sub_zero]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one X xp))
  linarith

end
end Spread.Binary
