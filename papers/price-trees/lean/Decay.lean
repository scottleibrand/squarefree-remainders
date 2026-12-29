import HalfLife

/-! Bounds in terms of the number of previous splits inside one branch. -/
namespace Ties
open Finset
noncomputable section
variable {p f : Word → ℝ} {a r j : Word} {l : List Word}

def decay (m : ℕ) : ℝ := (1/2:ℝ)^m

lemma decay_pos (m) : 0 < decay m := by unfold decay; positivity
lemma decay_succ (m) : decay (m+1) = decay m / 2 := by
  rw [decay,decay,pow_succ]; ring

lemma ParentsFirst.init (g : ParentsFirst (l++[j])) : ParentsFirst l :=
  ⟨(List.nodup_append.mp g.1).1,(List.pairwise_append.mp g.2).1⟩

lemma ParentsFirst.fresh (g : ParentsFirst (l++[j])) : j ∉ l :=
  fun e => (List.nodup_append.mp g.1).2.2 _ e _ List.mem_cons_self rfl

lemma ParentsFirst.empty (g : ParentsFirst (l++[j])) : branch j l = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a m
  obtain ⟨e,h⟩ := branch_mem.mp m
  exact (List.pairwise_append.mp g.2).2.2 _ e _ List.mem_cons_self
    (earlier_iff.mpr ⟨h,fun z => g.fresh (z.symm ▸ e)⟩)

lemma branch_in (l : List Word) (e : r <+: j) :
    (branch r (l++[j])).length = (branch r l).length + 1 := by
  simp [branch,e]

lemma branch_out (l : List Word) (e : ¬r <+: j) :
    (branch r (l++[j])).length = (branch r l).length := by simp [branch,e]

theorem Capped.decays (h : Capped p) (f : Word → ℝ) (g : ParentsFirst l) (a : Word) :
    -(3/5)*p a * decay (branch a l).length ≤ (sweep p f 0 l a).1 ∧
    (sweep p f 0 l a).1 ≤ 0 := by
  induction l using List.reverseRecOn generalizing a with
  | nil =>
    have := h.nn a
    simp [branch,decay]
    linarith
  | append_singleton l j ih =>
    rw [sweep_append,sweep_cons,sweep_nil]
    by_cases e : a = j
    · subst j
      rw [at_birth,branch_in l (List.prefix_refl _),g.empty]
      simp only [Prod.fst_sub,pushSoft,leaf,children,List.length_nil,decay]
      obtain ⟨x,y⟩ := birth_thin (h.nn a) (h.b a).1 (h.b a).2
      exact ⟨by linarith,y⟩
    by_cases m : a <+: j
    · obtain ⟨x,y⟩ := h.halves f (C:=sweep p f 0 l) (fun i => (ih g.init i).2)
        (earlier_iff.mpr ⟨m,e⟩)
      rw [branch_in _ m,decay_succ]
      exact ⟨by linarith [(ih g.init a).1],y⟩
    rw [branch_out _ m,away _ _ _ m]
    exact ih g.init _

lemma Capped.above (h : Capped p) (f : Word → ℝ) (g : ParentsFirst l) (e : a <+: r) :
    -(3/5)*p a * decay (branch r l).length ≤ (sweep p f 0 l a).1 := by
  apply le_trans _ (h.decays f g a).1
  have sub : cut r l.toFinset ⊆ cut a l.toFinset := by
    intro u m
    obtain ⟨s,t⟩ := mem_cut.mp m
    exact mem_cut.mpr ⟨s,e.trans t⟩
  have le : (branch r l).length ≤ (branch a l).length := by
    rw [branch_count _ g.1,branch_count _ g.1]
    exact card_le_card sub
  exact mul_le_mul_of_nonpos_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) le)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (h.nn a))

theorem exterior (H : Growth p) (f : Word → ℝ) (g : ParentsFirst l)
    (r : Word) (k : ℕ) :
    -(2/5)*p r*decay (branch r l).length ≤ (part (sweep p f 0 l) r k r.length).1 ∧
    (part (sweep p f 0 l) r k r.length).1 ≤ 0 := by
  rw [part,Prod.fst_sum]
  refine ⟨?_,sum_nonpos fun _ _ => (H.capped.decays f g _).2⟩
  have b : (∑ i ∈ Ico k r.length, -(3/5)*p (r.take i)*decay (branch r l).length) ≤
      ∑ i ∈ Ico k r.length, (sweep p f 0 l (r.take i)).1 :=
    sum_le_sum fun _ _ => H.capped.above f g (List.take_prefix _ _)
  apply le_trans _ b
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (by have := H.segment_sum r k; unfold part at this; linarith)
    (decay_pos _).le

#print axioms Capped.decays
#print axioms exterior
end
end Ties
