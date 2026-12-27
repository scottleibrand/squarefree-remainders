import SplitPure

namespace ShiftGap.Price.Shortlist
open Finset Real Filter Envelope Protected.Moment Orders
open scoped Classical
noncomputable section
variable {p q t j : ℕ} {S : Finset ℕ}

def totalAt (m : ℕ → ℕ) (j : ℕ) :=
  (m j:ℝ) * logToll ordinaryWeight m j

def FiniteTotal (m : ℕ → ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Finset ℕ, (∀ j ∈ F, 1 < j) → ∑ j ∈ F, totalAt m j ≤ C

lemma total_nonneg (m : ℕ → ℕ) (j : ℕ) : 0 ≤ totalAt m j := by
  have := val_nn ow_lo j
  unfold totalAt logToll
  positivity

lemma scale_total {m n : ℕ → ℕ} (le : m j ≤ 2*n j) :
    totalAt m j ≤ 6 * totalAt n j := by
  by_cases z : m j = 0
  · refine le_trans (b:=0) ?_ (mul_nonneg (by norm_num) (total_nonneg ..))
    simp [totalAt,z]
  have hn : 0 < n j := by omega
  have hm : 0 < m j := by omega
  have cmp : (m j:ℝ) ≤ 2*n j := by exact_mod_cast le
  have u := log_le_log (by positivity : 0 < (m j:ℝ)) cmp
  rw [log_mul (by norm_num) (by positivity)] at u
  have b := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have ub : 1 + (log (m j))^2 ≤ 3 * (1+(log (n j))^2) := by
    have a := pow_le_pow_left₀ (log_natCast_nonneg (m j))
      (show log (m j) ≤ 1 + log (n j) by linarith) 2
    linarith only [a,sq_nonneg (1-log (n j)),sq_nonneg (log (n j))]
  unfold totalAt logToll
  have h := val_nn ow_lo j
  refine (mul_le_mul cmp (mul_le_mul_of_nonneg_right ub h) (by positivity) (by positivity)).trans_eq ?_
  ring

/-- Ordinary orders may be deleted from this particular summability test.
A period can contain suppliers of both kinds. -/
theorem special_equiv : FiniteTotal copiesAt ↔ FiniteTotal exceptionalCount := by
  constructor
  · rintro ⟨C,cp,w⟩
    refine ⟨6*C,by positivity,fun F hF => ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (w F hF) (by norm_num : (0:ℝ) ≤ 6))
    rw [mul_sum]
    exact sum_le_sum fun j _ => scale_total (by have := col_split j;omega)
  rintro ⟨C,cp,w⟩
  refine ⟨6*C+ordinaryTotal,add_nonneg (by positivity) ordinaryTotal_nn,fun F hF => ?_⟩
  let T := F.filter fun j => copiesAt j ≤ 2*exceptionalCount j
  have sub : T ⊆ F := filter_subset ..
  rw [←sum_sdiff sub,add_comm]
  refine add_le_add ?_ (plain_total (fun j hj => ?_))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (w T (fun j hj => hF j (sub hj)))
      (by norm_num : (0:ℝ) ≤ 6))
    rw [mul_sum]
    exact sum_le_sum fun j hj => scale_total (mem_filter.mp hj).2
  exact lt_of_not_ge fun g => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,g⟩)

theorem special_control (u : FiniteTotal exceptionalCount) : TailControl copiesAt := by
  obtain ⟨C,cp,hc⟩ := special_equiv.mpr u
  exact LogBudget.control ⟨ordinaryWeight,C,protects (by norm_num),cp,hc⟩

theorem iff_special (u : FiniteTotal exceptionalCount) : saving ↔ 0 < θ :=
  iff_tail (special_control u)

#print axioms special_equiv
#print axioms iff_special
end
end ShiftGap.Price.Shortlist
