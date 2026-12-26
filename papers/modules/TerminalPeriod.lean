import TerminalTargets

/-! The smaller omissions may be chosen from a much shorter alphabet
than the original one. All local errors use the same absolute scale. -/
namespace Terminal
open Finset Filter BinaryLayer Representation Spread
open scoped Classical
noncomputable section
variable {B T j m h L y : ℕ} {δ : ℝ}

def sampling (B T h j : ℕ) (δ : ℝ) :=
  ∀ L ≤ h, ∀ x : ℕ,
    |total L j (safe B x) - model B T j x*(L:ℝ)^j| ≤ δ*(h:ℝ)^j ∧
    (L:ℝ)^j-(L.descFactorial j:ℝ) ≤ δ*(h:ℝ)^j

theorem local_period (cy : cycle B T) (dp : 0 < δ) (m : ℕ) :
    ∀ᶠ h : ℕ in atTop, sampling B T h (m+1) δ := by
  let j := m+1
  obtain ⟨J,per⟩ := eventually_atTop.mp (PlusRow.periods cy dp m)
  obtain ⟨N,cap⟩ := exists_nat_gt ((j:ℝ)^2/δ)
  let A := J+N+j
  obtain ⟨D,sm⟩ := exists_nat_gt ((A:ℝ)^j/δ)
  filter_upwards [eventually_ge_atTop D] with h big
  intro L le x
  by_cases small : L ≤ A
  · have hp : 0 < h := by
      exact_mod_cast (show 0 < (h:ℝ) from lt_of_lt_of_le
        ((by positivity : 0 ≤ (A:ℝ)^j/δ).trans_lt sm) (by exact_mod_cast big))
    have t : (L:ℝ)^j ≤ δ*(h:ℝ)^j := by
      refine (pow_le_pow_left₀ (by positivity) (by exact_mod_cast small : (L:ℝ) ≤ A) j).trans ?_
      rw [mul_comm δ,← div_le_iff₀ dp]
      exact sm.le.trans (by exact_mod_cast big.trans (Nat.le_self_pow (by unfold j;omega) h))
    obtain ⟨a,b⟩ := model_range cy.1 B j x
    have lo := mul_nonneg a (by positivity : 0 ≤ (L:ℝ)^j)
    have hi := mul_le_of_le_one_left (show 0 ≤ (L:ℝ)^j by positivity) b
    change |total L j (safe B x) - model B T j x*(L:ℝ)^j| ≤ _ ∧ _
    refine ⟨?_,(sub_le_self _ (by positivity)).trans t⟩
    change _ ≤ δ*(h:ℝ)^j
    rw [abs_le]
    constructor <;> linarith only [lo,hi,t,total_low L j (safe B x),total_high L j (safe B x)]
  have al : A < L := lt_of_not_ge small
  unfold A at al
  have v := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show (L:ℝ) ≤ h by exact_mod_cast le) j) dp.le
  refine ⟨(per L (by omega) x).trans v,?_⟩
  have a : (L-j)^j ≤ L.descFactorial j :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_sub_le_descFactorial ..)
  refine (sub_le_sub_left (by exact_mod_cast a : (↑(L-j:ℕ):ℝ)^j ≤ _) _).trans
    ((cutoff_cost (by omega : 0 < L) ?_).trans v)
  rw [Nat.cast_sub (by omega : j ≤ L),sub_sub_cancel,← sq,mul_comm δ,← div_le_iff₀ dp]
  exact cap.le.trans (by exact_mod_cast show N ≤ L by omega)

lemma restrict_loss (le : L ≤ h) (B j y : ℕ) :
    0 ≤ total L j (safe B (TerminalStatement.opposite B y)) - total L j (PlusRow.win y) ∧
    total L j (safe B (TerminalStatement.opposite B y)) - total L j (PlusRow.win y) ≤
      total h j (safe B (TerminalStatement.opposite B y)) - total h j (PlusRow.win y) := by
  have nn' (w : List ℕ) :
      0 ≤ flag (safe B (TerminalStatement.opposite B y) w) - flag (PlusRow.win y w) := by
    by_cases win : PlusRow.win y w
    · rw [yes win,yes (safe_win B win),sub_self]
    rw [no win,sub_zero]
    exact nn _
  rw [total,total,total,total,← sum_sub_distrib,← sum_sub_distrib]
  exact ⟨sum_nonneg fun _ _ => nn' _,sum_le_sum_of_subset_of_nonneg (tuples_mono le j)
    (fun _ _ _ => nn' _)⟩

#print axioms local_period
#print axioms restrict_loss
end
end Terminal
