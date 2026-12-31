import TangentTerminal
namespace CapHistory
open MeasureTheory Set Real AiryClock Tangent PowerGate PDF
noncomputable section
variable {v η L : ℝ} {D : Two v (8*η)} {b : Wall}

def tailEnd (D : Two v (8*η)) :=
  free v η D.endpoint (D.N-D.J)

lemma passTab (n i j : ℕ) (u : Hist) (b : Wall) (A s : ℝ) :
    times D.plan n (i+1) (nextTime u s) (tab b (8*η) (n+1) (j+1) A) =
      times D.plan n (i+1) (nextTime u s)
        (tab (slide b 1) (8*η) n j (A+stamp b (8*η) 0 (u 0+s))) := by
  apply timesCongr
  intro a ha
  have z : a n = u 0+s := by simpa [dropH,nextTime,push] using congrFun ha 0
  rw [tabStep,z]

/-- Carry the accumulated cost along every path and compare to the
ordered volume with the softer terminal score. -/
theorem timeHard (z : Sandwich D b L) (he : 0 ≤ η) (g : η < v) (j n i : ℕ)
    (last : i+n=D.N) (hard : i+j=D.J) (u : Hist) {A : ℝ} (pos : 0 ≤ A) :
    times D.plan n i u (tab (slide b i) (8*η) n j A) ≤
      pref v n (u 0) * Tangent.square (slide b i) (tailEnd D) η j A (u 0) := by
  have early := D.early
  have e : EndLaw v η (tailEnd D) := freeLaw he g _ _
  induction j generalizing i n u A with
  | zero =>
    unfold tailEnd
    rw [show D.N-D.J=n by omega]
    exact flatTab D he g n i last (by omega) u _ _
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have t := timeFn D.plan n (i+1) (tabPay (slide b i) D.hd (n+1) (j+1) pos)
      rw [times,Tangent.square]
      refine orderHard D.hv n (u 0) ((slide b i) 0)
        (fun s => mul_nonneg ((scorePay _ i).nn _) (t.nn _))
        (squareInt e (slide b i) j pos) ?_ ?_
      · intro s hs
        have r : i < D.J := by omega
        have a : ¬ D.wall (i+1) ≤ u 0+s :=
          not_le.mpr (lt_of_lt_of_le (by simpa [slide] using hs) (z.lower i r))
        simp [scoreAt,Two.plan,Two.hard,r,a]
      intro s
      refine (mul_le_of_le_one_left (t.nn (nextTime u s)) (scoreLe D.plan i _)).trans ?_
      rw [passTab, show slide (slide b i) 1 = slide b (i+1) by
        funext l; simp [slide,Nat.add_assoc]]
      exact ih n (i+1) (by omega) (by omega) (nextTime u s) (add_nonneg pos (exp_pos _).le)

def unmarked (D : Two v (8*η)) (b : Wall) (t : ℝ) :=
  mass b (tailEnd D) D.J t

theorem paidUnmarked (z : Sandwich D b L) (a : Barrier v η b) (g : η < v) (u : Hist) :
    paid D b L u ≤ tabFactor (8*η) L * (pref v D.N (u 0) *
      (secondLoss η * (1+max 0 (u 0-b 0)) * unmarked D b (u 0))) := by
  have h := timeHard z a.small.le g D.J D.N 0 (zero_add _) (zero_add _) u zero_le_one
  rw [show slide b 0 = b by ext; simp [slide]] at h
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact h.trans (mul_le_mul_of_nonneg_left (squareBound (freeLaw a.small.le g _ _) a _ _)
    (prefPos D.hv _ _).le)
end
end CapHistory
#print axioms CapHistory.timeHard
#print axioms CapHistory.paidUnmarked
