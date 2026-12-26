import PairEndWeights

/-! The positive-exponent success count in Towell's notation.
The real logarithm and the number of available powers differ by
rounding. A strict gap below the threshold pays for this rounding. -/
namespace PairEnd
open Finset Filter Real ShiftGap.Envelope ShiftGap.Orders ShiftGap.Rankin
open SlopeStatement ExceptionQuestion PowerStatement Probe
open scoped Classical
noncomputable section

def low_success (a : ℝ) (n : ℕ) :=
  2 < n ∧ Odd n ∧ ((successes n).card:ℝ) < a * (log (n:ℝ) / log 2)

lemma convert {a b : ℝ} (pos : 0 < a) (gap : a < b) :
    ∀ᶠ n : ℕ in atTop, low_success a n → deficit b n := by
  obtain ⟨L,lt⟩ := exists_nat_gt (a/(b-a))
  filter_upwards [eventually_ge_atTop (2^L+1),eventually_ge_atTop 9] with n large hn
  rintro ⟨_,odd,low⟩
  have hl : L ≤ length n := Nat.le_log_of_pow_le (by decide) (by omega)
  have lp : 0 < length n := legal_iff.mpr (by norm_num;omega)
  have height : 3 ≤ H n := Nat.le_log_of_pow_le (by decide) (show 2^3 ≤ n by omega)
  have up : n ≤ 2^(length n+1) := by
    have e : n-1 < 2^(length n+1) := Nat.lt_pow_succ_log_self (by decide) (n-1)
    omega
  have ceil : log (n:ℝ) / log 2 ≤ (length n:ℝ)+1 := by
    rw [div_le_iff₀ (log_pos (by norm_num))]
    have e := log_le_log (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ))
      (Nat.cast_le.mpr up)
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_add,Nat.cast_one] at e
    exact e
  have slack := (div_lt_iff₀' (sub_pos.mpr gap)).mp (lt.trans_le (Nat.cast_le.mpr hl))
  refine ⟨odd,1,le_rfl,height,?_⟩
  rw [Slope.single_fraction odd,div_lt_iff₀ (by exact_mod_cast lp : 0 < (length n:ℝ))]
  exact (low.trans_le (mul_le_mul_of_nonneg_left ceil pos.le)).trans (by linarith only [slack])

theorem real_log {a : ℝ} (pos : 0 < a) (sm : a < θ) :
    atMost (total (low_success a)) (5/8) := by
  obtain ⟨b,ab,bt⟩ := exists_between sm
  obtain ⟨L,large⟩ := eventually_atTop.mp (convert pos ab)
  intro β bp
  obtain ⟨C,cp,bound⟩ := simultaneous b bt β bp
  refine ⟨C+L,by positivity,fun X xp => ?_⟩
  have sub : (Icc 1 X).filter (low_success a) ⊆ (Icc 1 X).filter (deficit b) ∪ Icc 1 L := by
    intro n hn
    obtain ⟨h,q⟩ := mem_filter.mp hn
    by_cases l : L ≤ n
    · exact mem_union_left _ (mem_filter.mpr ⟨h,large n l q⟩)
    exact mem_union_right _ (mem_Icc.mpr ⟨(mem_Icc.mp h).1,by omega⟩)
  have s := (card_le_card sub).trans (card_union_le ..)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at s
  have via : total (low_success a) X ≤ total (deficit b) X + L := by
    unfold Probe.total
    exact_mod_cast s
  rw [add_mul]
  exact via.trans (add_le_add (bound X xp) (le_mul_of_one_le_right (by positivity)
    (one_le_rpow (by exact_mod_cast xp) (by linarith only [bp]))))

theorem towell {δ : ℝ} (dp : 0 < δ) (dt : δ < θ) :
    atMost (total (low_success (θ-δ))) (5/8) :=
  real_log (sub_pos.mpr dt) (sub_lt_self _ dp)

#print axioms towell
end
end PairEnd
