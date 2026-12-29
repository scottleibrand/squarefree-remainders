import Ordered

/-! Lower sums over finitely many selected open cells. Ties are omitted,
not charged to two cells. This version allows a different set of retained
children at each level, including a row with no children. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def cell (n : ℝ) (i : ℕ) := Ioo ((i:ℝ)/n) (((i:ℝ)+1)/n)

lemma separate_cells {n : ℝ} (hn : 0 < n) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell n i) (cell n j) := by
  have e {i j : ℕ} (h : i < j) : Disjoint (cell n i) (cell n j) := by
    have a : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    apply Set.disjoint_left.mpr
    exact fun _ u v => (lt_of_lt_of_le u.2 (div_le_div_of_nonneg_right a hn.le)).not_ge v.1.le
  rcases lt_or_gt_of_ne h with a|a
  · exact e a
  · exact (e a).symm

lemma pay_row {n : ℝ} (hn : 0 < n) (I : Finset ℕ) (amt : ℕ → ℝ)
    {a s : ℝ} {f : ℝ → ℝ} (i : IntegrableOn f (Ioo a s))
    (nn : ∀ p ∈ Ioo a s, 0 ≤ f p)
    (fits : ∀ k ∈ I, cell n k ⊆ Ioo a s)
    (bound : ∀ k ∈ I, ∀ p ∈ cell n k, n*amt k ≤ f p) :
    ∑ k ∈ I, amt k ≤ ∫ p in Ioo a s, f p := by
  let g (k : ℕ) := (cell n k).indicator (fun _ => n*amt k)
  have ig (k : ℕ) (_ : k ∈ I) : IntegrableOn (g k) (Ioo a s) :=
    (integrable_const _).indicator measurableSet_Ioo
  have h (p : ℝ) (hp : p ∈ Ioo a s) : ∑ k ∈ I, g k p ≤ f p := by
    by_cases w : ∃ k ∈ I, p ∈ cell n k
    · obtain ⟨k,hk,u⟩ := w
      rw [Finset.sum_eq_single_of_mem k hk]
      · simpa only [g,indicator_of_mem u] using bound k hk p u
      intro j _ ne
      exact indicator_of_notMem (Set.disjoint_left.mp (separate_cells hn ne.symm) u) _
    rw [Finset.sum_eq_zero (fun k hk => indicator_of_notMem
      (show p ∉ cell n k from fun c => w ⟨k,hk,c⟩) (fun _ => n*amt k))]
    exact nn p hp
  have t := integral_mono_ae (integrable_finsetSum I ig) i
    ((ae_restrict_mem measurableSet_Ioo).mono h)
  rw [integral_finsetSum I ig] at t
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) t
  intro k hk
  unfold g
  have hcell : MeasurableSet (cell n k) := measurableSet_Ioo
  rw [integral_indicator_const _ hcell,measureReal_restrict_apply hcell,
    inter_eq_self_of_subset_left (fits k hk),cell,Real.volume_real_Ioo_of_le
      (div_le_div_of_nonneg_right (by linarith) hn.le),smul_eq_mul]
  field_simp
  ring

lemma positiveScore.leading_nn {F : State → ℝ} (h : positiveScore F)
    {s p : ℝ} (hp : p ∈ Ioo (0:ℝ) s) : 0 ≤ leading s F p := by
  have u := sub_pos.mpr hp.2
  unfold leading charge
  refine div_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg u.le _) ?_)) hp.1.le
  apply integral_nonneg_of_ae
  filter_upwards [state_box u] with ω hw
  exact h.step p _ _ hw.1

theorem grid_row {n : ℝ} (hn : 0 < n) (I : Finset ℕ) (amt : ℕ → ℝ)
    {s : ℝ} (hs : 0 < s) {F : State → ℝ} (hf : Safe F) (h : positiveScore F)
    (fits : ∀ k ∈ I, cell n k ⊆ Ioo (1/n) s)
    (bound : ∀ k ∈ I, ∀ p ∈ cell n k, n*amt k ≤ leading s F p) :
    ∑ k ∈ I, amt k ≤ charge s F := by
  have h0 : (0:ℝ) < 1/n := by positivity
  obtain ⟨v,i⟩ := integrated_largest h0 hs hf h
  exact (pay_row hn I amt i (fun p hp => h.leading_nn ⟨h0.trans hp.1,hp.2⟩) fits bound).trans v

#print axioms grid_row
end Peaks
