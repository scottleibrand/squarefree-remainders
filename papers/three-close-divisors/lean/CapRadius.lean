import CapDrift
namespace CapHistory
open MeasureTheory Real Finset PowerGate AiryClock PDF
noncomputable section

def sizeAt (i : ℕ) (p : Trace) :=
  (∑ j ∈ range i, |p.2 j|) / exp (p.1 0)

lemma sizeNN (i : ℕ) (p : Trace) : 0 ≤ sizeAt i p :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le

lemma sizeStep (i : ℕ) (p : Trace) (s y : ℝ) (h : |y| ≤ exp (p.1 0+s)) :
    sizeAt (i+1) (advanceBy p s y) ≤ 1+exp (-s)*sizeAt i p := by
  unfold sizeAt
  rw [sum_range_succ']
  change ((∑ j ∈ range i, |p.2 j|) + |y|) / exp (p.1 0+s) ≤ _
  rw [add_div,add_comm]
  apply add_le_add (div_le_one_of_le₀ h (exp_pos _).le)
  rw [exp_add,exp_neg]
  exact le_of_eq (by field_simp)

variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)

theorem pathUnit (n i : ℕ) (p : Trace) {f : Trace → ℝ} (hf : Pay f)
    (unit : ∀ q, f q ≤ 1) :
    paths P n i p f ≤ P.norm n i (p.1 0) := by
  have r := pathsMono P n i p hf (Pay.const zero_le_one) (fun q _ _ _ => unit q)
  simpa [pathsConst] using r

/-- Maximal inequality for an entire scored trajectory, without
normalizing by its acceptance probability or binning any times. -/
theorem maxLoad (rate : b ≤ 1) (n i : ℕ) (last : (G (i+n)).rate = v)
    (l L : ℝ) (hl : 1 ≤ l) (p : Trace) {f : Trace → ℝ} (hf : Pay f)
    (unit : ∀ q, f q ≤ 1)
    (bad : ∀ q, back n q = p → (Legal p → Legal q) → 0 < f q →
      ∃ a r, i ≤ a ∧ a+r = i+n ∧ L ≤ sizeAt a (back r q)) :
    exp (l*L) * paths P n i p f ≤
      P.norm n i (p.1 0) * (exp (l*sizeAt i p) + n * debit l) := by
  have ll : 0 ≤ l := by linarith
  induction n generalizing i p with
  | zero =>
    simp only [paths,Plan.norm,Nat.cast_zero,zero_mul,add_zero,one_mul]
    by_cases z : 0 < f p
    · obtain ⟨a,r,t,e,h⟩ := bad p (backZero p) id z
      rw [show r=0 by omega,backZero,show a=i by omega] at h
      exact (mul_le_of_le_one_right (exp_pos _).le (unit p)).trans
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ll))
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_of_not_gt z)).trans (exp_pos _).le
  | succ n ih =>
    have r := (Model.normBounds P (n+1) i (p.1 0)).1
    by_cases hi : L ≤ sizeAt i p
    · have t := mul_le_mul_of_nonneg_left (pathUnit P (n+1) i p hf unit) (exp_pos (l*L)).le
      apply t.trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_le_of_nonneg (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ll))
          (by unfold debit;positivity)) r
    have e : (G (i+1+n)).rate = v := by rw [show i+1+n=i+(n+1) by omega];exact last
    let F := fun s => exp (l*L) * ∫ y, paths P n (i+1) (advanceBy p s y) f
      ∂(marks (p.1 0+s)).law
    have z (s : ℝ) (hs : 0 < s) : 0 ≤ F s ∧ F s ≤ P.norm n (i+1) (p.1 0+s) *
        (exp (l*(1+exp (-s)*sizeAt i p)) + n * debit l) := by
      have a := pathFn P n (i+1) hf
      refine ⟨mul_nonneg (exp_pos _).le (integral_nonneg fun y => a.nn _),?_⟩
      unfold F
      rw [← integral_const_mul]
      let B := P.norm n (i+1) (p.1 0+s) *
        (exp (l*(1+exp (-s)*sizeAt i p)) + n * debit l)
      have m : Measurable (advanceBy p s) :=
        advanceByM.comp (measurable_prodMk_left (x:=(p,s)))
      apply le_trans _ (show (∫ _ : ℝ, B ∂(marks (p.1 0+s)).law) ≤ B by simp)
      apply integral_mono_ae (((a.comp m).int _).const_mul _) (integrable_const B)
      filter_upwards [markSupport (p.1 0+s)] with y hy
      apply (ih (i+1) e (advanceBy p s y) ?_).trans
      · exact mul_le_mul_of_nonneg_left (add_le_add
          (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sizeStep i p s y hy) ll)) le_rfl)
          (Model.normBounds P n (i+1) (p.1 0+s)).1
      intro q u law h
      have old : back (n+1) q = p := by rw [Nat.add_comm n 1,←backBack,u,backAdvance]
      obtain ⟨j,k,t,g,hj⟩ := bad q old (fun h => law (legalStep h hs hy)) h
      have neq : j ≠ i := by
        rintro rfl
        rw [show k=n+1 by omega,old] at hj
        exact hi hj
      exact ⟨j,k,by omega,by omega,hj⟩
    have step := amortize P rate n i e (p.1 0) l (sizeAt i p) (n*debit l) hl (sizeNN ..) z
    rw [paths,scoreEval,← integral_const_mul]
    apply le_trans _ (step.trans (le_of_eq (by push_cast;ring)))
    exact le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun s _ => mul_left_comm ..)

end
end CapHistory
#print axioms CapHistory.maxLoad
