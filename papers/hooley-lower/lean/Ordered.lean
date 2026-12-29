import Mixture

/-! The third-largest piece either exceeds the remaining mass or does not.
This single comparison separates the triple and quadruple credits. -/
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def positiveScore (F : State → ℝ) := ∀ z b, Box z.2 b → 0 ≤ F z

lemma gain_pos : positiveScore gain := fun z _ h => (gain_bounds z h).1

lemma positiveScore.step {F : State → ℝ} (h : positiveScore F) (p : ℝ) :
    positiveScore (before p F) := by
  intro z b hz
  rw [before]; split
  · exact h _ _ (hz.shift p)
  exact le_rfl

lemma positiveScore.recover (p : ℝ) (S : Set ℝ) : positiveScore (Peaks.recover p S) := by
  intro z b hz
  unfold Peaks.recover restrictMax
  by_cases a : z.1 ∈ S
  · rw [indicator_of_mem a]
    exact gain_pos _ _ (hz.shift p)
  rw [indicator_of_notMem a]

lemma ordered_step {p q : ℝ} (h : q ≤ p) (F : State → ℝ) :
    before q (before p F) = before q (fun z => F (put p z)) := by
  funext z
  by_cases a : z.1 ≤ q
  · have k : (put q z).1 ≤ p := max_le h (a.trans h)
    simp only [before,ite_eq_left a,ite_eq_left k]
  simp only [before,ite_eq_right a]

lemma recover_step {p q : ℝ} {S : Set ℝ} (h : q ∈ S) :
    before q (recover p S) = before q (fun z => gain (put p z)) := by
  funext z
  by_cases a : z.1 ≤ q
  · have k : (put q z).1 ∈ S := by change max q z.1 ∈ S; rwa [max_eq_left a]
    simp only [before,ite_eq_left a,recover,restrictMax,indicator_of_mem k]
  simp only [before,ite_eq_right a]

def dens3 (p q z : ℝ) :=
  64 * charge (1-p-q-z) (fun t => gain (pack [p,q,z] t))

def dens4 (p q z j : ℝ) :=
  256 * charge (1-p-q-z-j) (fun t => gain (pack [p,q,z,j] t))

lemma triple_order {p q z : ℝ} (hq : q ≤ p) (hz : z ≤ q)
    (hs : 0 < 1-p-q-z) (gap : 1-p-q-z ≤ z) :
    64 * charge (1-p-q-z) (before z (before q (before p gain))) = dens3 p q z := by
  rw [ordered_step hq,ordered_step hz,remove_order hs gap]
  rfl

lemma switch_order {p q z : ℝ} (h : q ∈ switchSet p) (hz : z ≤ q)
    (hs : 0 < 1-p-q-z) (gap : 1-p-q-z ≤ z) :
    64 * charge (1-p-q-z) (before z (before q (recover p (switchSet p)))) = dens3 p q z := by
  rw [recover_step h,ordered_step hz,remove_order hs gap]
  rfl

lemma four_order {p q z j : ℝ} (hq : q ≤ p) (hz : z ≤ q) (hj : j ≤ z)
    (hs : 0 < 1-p-q-z-j) (gap : 1-p-q-z-j ≤ j) :
    256 * charge (1-p-q-z-j) (before j (before z (before q (before p gain)))) =
      dens4 p q z j := by
  rw [ordered_step hq,ordered_step hz,ordered_step hj,remove_order hs gap]
  rfl

theorem split_third {s a : ℝ} (ha : 0 < a) (hb : a ≤ s/2)
    {F : State → ℝ} (hf : Safe F) (hn : positiveScore F)
    {X Y : ℝ → ℝ} (ix : IntegrableOn X (Ioo a (s/2)))
    (iy : IntegrableOn Y (Ioo (s/2) s))
    (four : ∀ z ∈ Ioo a (s/2), X z ≤ leading s F z)
    (three : ∀ z ∈ Ioo (s/2) s, Y z ≤ leading s F z) :
    (∫ z in Ioo a (s/2), X z) + (∫ z in Ioo (s/2) s, Y z) ≤ charge s F := by
  have hs : 0 < s := by linarith
  have hi : s/2 ≤ s := by linarith
  obtain ⟨h,k⟩ := integrated_largest ha hs hf hn
  have ka := k.mono_set (Ioo_subset_Ioo_right hi)
  have kb := k.mono_set (Ioo_subset_Ioo_left hb)
  have u := integral_mono_ae ix ka ((ae_restrict_mem measurableSet_Ioo).mono four)
  have v := integral_mono_ae iy kb ((ae_restrict_mem measurableSet_Ioo).mono three)
  apply le_trans (add_le_add u v)
  apply le_trans _ h
  rw [← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_of_le hi,← intervalIntegral.integral_of_le (hb.trans hi)]
  exact le_of_eq (intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb).mpr ka)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hi).mpr kb))

#print axioms triple_order
#print axioms switch_order
#print axioms four_order
#print axioms split_third
end Peaks
