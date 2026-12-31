import CapFubini
namespace CapHistory
open MeasureTheory Real PowerGate AiryClock PDF Set
noncomputable section

def back (n : ℕ) (p : Trace) : Trace := (dropH n p.1,dropH n p.2)
lemma backM (n : ℕ) : Measurable (back n) :=
  ((dropMeas n).comp measurable_fst).prodMk ((dropMeas n).comp measurable_snd)
@[simp] lemma backZero (p : Trace) : back 0 p = p := by simp [back]
lemma backBack (a n : ℕ) (p : Trace) : back a (back n p) = back (a+n) p := by
  simp [back,dropDrop]
@[simp] lemma backAdvance (p : Trace) (s y : ℝ) : back 1 (advanceBy p s y) = p := by
  simp [back,advanceBy,nextTime]

def Legal (p : Trace) := Antitone p.1 ∧ ∀ j, |p.2 j| ≤ exp (p.1 j)

theorem legalStep {p : Trace} (hp : Legal p) {s y : ℝ} (hs : 0 < s)
    (hy : |y| ≤ exp (p.1 0+s)) : Legal (advanceBy p s y) := by
  constructor
  · rintro (_|j) (_|k) a
    · exact le_rfl
    · exact (hp.1 (Nat.zero_le k)).trans (le_add_of_nonneg_right hs.le)
    · omega
    · exact hp.1 (Nat.le_of_succ_le_succ a)
  · rintro (_|j)
    · exact hy
    · exact hp.2 j

lemma markSupport (u : ℝ) : ∀ᵐ y ∂(marks u).law, |y| ≤ exp u := by
  simp only [abs_le]
  rw [ae_iff]
  change (marks u).law (Icc (-exp u) (exp u))ᶜ = 0
  rw [PDF.law,withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro y hy
  change y ∉ Icc (-exp u) (exp u) at hy
  simp [marks,mark,hy]

variable {v b : ℝ} {G : ℕ → Gate b} (P : Plan v G)
def afterGap (i : ℕ) (p : Trace) (f : Trace → ℝ) (s : ℝ) :=
  scoreAt P i (p.1 0+s) * ∫ y, f (advanceBy p s y) ∂(marks (p.1 0+s)).law

lemma afterPay (i : ℕ) (p : Trace) {f : Trace → ℝ} (hf : Pay f) :
    Pay (afterGap P i p f) := by
  have m : Measurable (fun s : ℝ => p.1 0+s) := measurable_const.add measurable_id
  exact ((scorePay P i).comp m).mul (markedPay m (g:=fun s y => f (advanceBy p s y))
    (hf.comp (advanceByM.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))))

theorem stepMono (i : ℕ) (p : Trace) {f g : Trace → ℝ} (hf : Pay f) (hg : Pay g)
    (z : ∀ s, 0 < s → ∀ y, |y| ≤ exp (p.1 0+s) →
      f (advanceBy p s y) ≤ g (advanceBy p s y)) :
    paths P 1 i p f ≤ paths P 1 i p g := by
  apply integral_mono_ae ((afterPay P i p hf).int (delay P.pos).law)
    ((afterPay P i p hg).int _)
  filter_upwards [positive P.pos] with s hs
  apply mul_le_mul_of_nonneg_left _ ((scorePay P i).nn (p.1 0+s))
  have m : Measurable (advanceBy p s) := advanceByM.comp (measurable_prodMk_left (x:=(p,s)))
  exact integral_mono_ae ((hf.comp m).int _) ((hg.comp m).int _)
    ((markSupport _).mono (z s hs))

theorem stepAdd (i : ℕ) (p : Trace) {f g : Trace → ℝ} (hf : Pay f) (hg : Pay g) :
    paths P 1 i p (fun z => f z+g z) = paths P 1 i p f + paths P 1 i p g := by
  change (∫ s, afterGap P i p (fun z => f z+g z) s ∂(delay P.pos).law) = _
  have e (s) : afterGap P i p (fun z => f z+g z) s = afterGap P i p f s+afterGap P i p g s := by
    have m : Measurable (advanceBy p s) := advanceByM.comp (measurable_prodMk_left (x:=(p,s)))
    unfold afterGap
    rw [integral_add ((hf.comp m).int _) ((hg.comp m).int _),mul_add]
  simp_rw [e]
  exact integral_add ((afterPay P i p hf).int _) ((afterPay P i p hg).int _)

lemma peel (n i : ℕ) (p : Trace) (f : Trace → ℝ) :
    paths P (n+1) i p f = paths P 1 i p (fun z => paths P n (i+1) z f) := rfl

theorem pathsMono (n i : ℕ) (p : Trace) {f g : Trace → ℝ} (hf : Pay f) (hg : Pay g)
    (z : ∀ q, back n q = p → p.1 0 ≤ q.1 0 → (Legal p → Legal q) → f q ≤ g q) :
    paths P n i p f ≤ paths P n i p g := by
  induction n generalizing i p with
  | zero => exact z p (backZero _) le_rfl id
  | succ n ih =>
    rw [peel,peel]
    apply stepMono P _ _ (pathFn P _ _ hf) (pathFn P _ _ hg)
    intro s hs y hy
    apply ih
    intro q h a l
    apply z
    · rw [Nat.add_comm n 1,← backBack,h,backAdvance]
    · exact (le_add_of_nonneg_right hs.le).trans a
    · exact fun hp => l (legalStep hp hs hy)

theorem pathsAdd (n i : ℕ) (p : Trace) {f g : Trace → ℝ} (hf : Pay f) (hg : Pay g) :
    paths P n i p (fun z => f z + g z) = paths P n i p f + paths P n i p g := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [peel,peel P n _ _ f,peel P n _ _ g]
    simp_rw [ih]
    exact stepAdd P _ _ (pathFn P _ _ hf) (pathFn P _ _ hg)

theorem pathsMul (n i : ℕ) (p : Trace) (r : ℝ) (f : Trace → ℝ) :
    paths P n i p (fun z => r*f z) = r * paths P n i p f := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [paths,paths]
    simp_rw [ih,integral_const_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_left_comm ..)

lemma pathsZero (n i : ℕ) (p : Trace) {f : Trace → ℝ} (hf : Pay f)
    (z : ∀ q, back n q = p → p.1 0 ≤ q.1 0 → (Legal p → Legal q) → ¬ 0 < f q) :
    paths P n i p f ≤ 0 := by
  apply (pathsMono P n i p hf (Pay.const (le_refl (0:ℝ)))
    (fun q h a b => le_of_not_gt (z q h a b))).trans
  simp [pathsConst]

end
end CapHistory
#print axioms CapHistory.pathsMono
#print axioms CapHistory.pathsAdd
