import BoxTree
noncomputable section
open MeasureTheory Set Filter Topology StickFour
namespace Peaks

def chosen (sw : Bool) (p : ℝ) : State → ℝ :=
  if sw then recover p (switchSet p) else before p gain

lemma chosen_safe (sw : Bool) (p : ℝ) : Safe (chosen sw p) ∧ positiveScore (chosen sw p) := by
  cases sw
  · exact ⟨gain_safe.beforeS p,gain_pos.step p⟩
  exact ⟨recover_safe p (switch_meas p),positiveScore.recover _ _⟩

structure Marks (sw : Bool) (l u a d : ℝ) where
  n : ℝ
  hn : 0 < n
  I : Finset ℕ
  A : ℕ → ℝ
  B : ℕ → ℝ
  value : a ≤ ∑ i ∈ I, A i
  loss : ∑ i ∈ I, B i ≤ d
  fits : ∀ i ∈ I, 1/n ≤ L n i ∧ U n i ≤ l ∧ U n i ≤ 1-u
  policy : sw = true → ∀ i ∈ I, 1 ≤ l+2*L n i ∧ 0 ≤ J u (L n i)
  child : ∀ i ∈ I, Tree [l,L n i] [u,U n i] (L n i) (u*den i) (A i) (B i)

theorem Marks.sound {sw : Bool} {p l u a d : ℝ} (m : Marks sw l u a d)
    (hm : moment ≤ cap) (hp : p ∈ Ioo l u) (hp0 : p ∈ Ioo (0:ℝ) 1) :
    Cash a d ≤ 4/u * charge (1-p) (chosen sw p) := by
  have h := chosen_safe sw p
  have hu := hp0.1.trans hp.2
  have fits (i : ℕ) (hi : i ∈ m.I) : cell m.n i ⊆ Ioo (1/m.n) (1-p) :=
    Ioo_subset_Ioo (m.fits i hi).1 ((m.fits i hi).2.2.trans (sub_le_sub_left hp.2.le _))
  refine (cash_sum hm m.value m.loss).trans
    (scaled_children (sub_pos.mpr hp0.2) m.hn (by positivity) h.1 h.2 m.I _ fits ?_)
  intro i hi q hq
  have hd : 0 < den i := by unfold den; positivity
  have e := Tree.sound (m.child i hi) hm (mul_pos hu hd)
    (.cons hp.1.le (.cons hq.1.le .nil)) (.cons hp.2.le (.cons hq.2.le .nil))
  have r : residual [p,q] = 1-p-q := by simp [residual]; ring
  have hx := (fits i hi hq).2
  have g : 0 < residual [p,q] := by rw [r]; linarith
  have f := e g (h.1.beforeS q) (h.2.step q)
  have dme : 4 ^ ([p,q].length)/(u*den i) = (4:ℝ)/u*4/den i := by
    simp only [List.length_cons,List.length_nil]
    field_simp
  rw [dme,r] at f
  apply f
  intro z hz
  have lt : q < p := (hq.2.trans_le (m.fits i hi).2.1).trans hp.1
  have eq : before q (chosen sw p) = before q (fun w => gain (put p w)) := by
    cases sw with
    | false => exact ordered_step lt.le gain
    | true =>
      have w := m.policy rfl i hi
      exact recover_step (switch_test hp hq (m.fits i hi).2.1 w.1 w.2)
  rw [eq,before,ite_eq_left (hz.trans hq.1.le)]
  rfl

#print axioms Marks.sound
end Peaks
