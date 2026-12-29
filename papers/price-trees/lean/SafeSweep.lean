import Magnitude

/-! The coefficient and sensitivity bounds hold for the concrete fold,
including all prefixes. The residual lower bound counts only updates
within the specified subtree. -/
namespace Ties
open Real
noncomputable section

variable {p f : Word → ℝ} {C : State} {a j : Word}

lemma Safe.changed (H : Growth p) (h : Safe p C) (hf : ∀ w, |f w| ≤ p w)
    (e : earlier a j) :
    (C a).1 ≤ (addSplit p f C j a).1 ∧ (addSplit p f C j a).1 ≤ (C a).1/5 ∧
    |(addSplit p f C j a).2| ≤ 3*p a := by
  have u := h.inputs H f j a.length
  rw [input_step p f C e,Prod.fst_add] at u
  have v := h.inputs H f j (a.length+1)
  have g := gate_contract (H.pos j) (h.high a) u v
  rw [at_ancestor p f C e,evalPath,evalPath,input_step p f C e]
  exact ⟨g.1,g.2,propagate (H.pos j) (hf j) (h.vel_path H hf _ _) (h.vel a) u v
    (h.high a) (h.low a)⟩

lemma Safe.created (H : Growth p) (h : Safe p C) (hf : ∀ w, |f w| ≤ p w) (a : Word) :
    -p a ≤ (addSplit p f C a a).1 ∧ (addSplit p f C a a).1 ≤ -p a/10 ∧
    |(addSplit p f C a a).2| ≤ 3*p a := by
  have u := h.inputs H f a a.length
  rw [input_band_end] at u
  have b := birth_bounds (H.pos a) (H.bonus_limits a).2
  rw [at_birth]
  exact ⟨b.1,b.2,propagate_birth (hf a) (H.bonus_tangent hf a) u⟩

theorem Safe.add (H : Growth p) (h : Safe p C) (hf : ∀ w, |f w| ≤ p w) (j : Word) :
    Safe p (addSplit p f C j) := by
  have all (a : Word) : -p a ≤ (addSplit p f C j a).1 ∧
      (addSplit p f C j a).1 ≤ 0 ∧ |(addSplit p f C j a).2| ≤ 3*p a := by
    by_cases e : a = j
    · subst j
      obtain ⟨l,u,v⟩ := h.created H hf a
      exact ⟨l,by linarith [H.pos a],v⟩
    by_cases g : a <+: j
    · obtain ⟨l,u,v⟩ := h.changed H hf (earlier_iff.mpr ⟨g,e⟩)
      exact ⟨(h.low _).trans l,by linarith [h.high a],v⟩
    rw [away _ _ _ g]
    exact ⟨h.low a,h.high a,h.vel a⟩
  exact ⟨fun a => (all a).1,fun a => (all a).2.1,fun a => (all a).2.2⟩

theorem Safe.run (H : Growth p) (h : Safe p C) (hf : ∀ w, |f w| ≤ p w) (l : List Word) :
    Safe p (sweep p f C l) := by
  induction l generalizing C with
  | nil => exact h
  | cons j l ih => exact ih (h.add H hf j)

lemma bump_bounded (H : Growth p) (i u : Word) : |bump p i u| ≤ p u := by
  unfold bump
  split
  · subst u
    exact (abs_of_pos (H.pos i)).le
  · rw [abs_zero]
    exact (H.pos _).le

theorem Safe.at_end (H : Growth p) (i : Word) (l : List Word) :
    Safe p (sweep p (bump p i) 0 l) :=
  (Safe.zero H).run H (bump_bounded H i) l

/-- A coefficient that has already been born cannot lose more than a
factor 5 per subsequent update from inside its branch. -/
theorem Safe.remains (H : Growth p) (h : Safe p C) (hf : ∀ w, |f w| ≤ p w)
    (l : List Word) (e : a ∉ l) :
    -(C a).1 / 5^(l.filter (fun w => decide (a <+: w))).length ≤ -(sweep p f C l a).1 := by
  induction l generalizing C with
  | nil => simp
  | cons j l ih =>
    rw [List.mem_cons,not_or] at e
    rw [sweep_cons]
    apply le_trans _ (ih (h.add H hf j) e.2)
    by_cases g : a <+: j
    · have hg := (h.changed H hf (earlier_iff.mpr ⟨g,e.1⟩)).2.1
      simp only [List.filter_cons, decide_eq_true_eq,g,ite_true,List.length_cons,pow_succ']
      rw [← div_div,div_le_div_iff_of_pos_right (by positivity)]
      linarith
    · simp [g,away _ _ _ g]

#print axioms Safe.at_end
#print axioms Safe.remains
end
end Ties
