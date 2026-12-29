import Preserve

/-! Sign and magnitude of every derivative in any price order. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U : Finset Word} {i : Word} {l : List Word}

theorem pay_ranges (H : Growth p) (s : Ancestral S)
    (g : ParentsFirst l) (a : Ancestral l.toFinset) (e : l.toFinset ⊆ S) (m : i ∈ l) :
    ∀ U, TailOf S U → RangeAt i l U (pay p i l U) := by
  induction l using List.reverseRecOn with
  | nil => simp at m
  | append_singleton l j ih =>
    intro U h
    have atj : j ∈ S := e (by simp)
    by_cases ne : j = i
    · subst j
      have v : Vacant i (l++[i]) := by
        intro b mb
        have q : i++[b] ≠ i := fun z => by simpa using congrArg List.length z
        have y := (List.mem_append.mp mb).resolve_right (fun c => q (List.mem_singleton.mp c))
        have u : i++[b] ∈ branch i l := branch_mem.mpr ⟨y,List.prefix_append _ _⟩
        rw [g.empty] at u
        simp at u
      exact ⟨fun _ => pay_start H h s atj (g.tree a) g.fresh,fun u => (u v).elim⟩
    have x := ih g.init (g.tree a)
      (fun _ t => e (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp t))))
      ((List.mem_append.mp m).resolve_right (fun z => ne (List.mem_singleton.mp z).symm))
    by_cases y : ∀ b, j ≠ i++[b]
    · obtain ⟨w,u,d,k⟩ := pay_quiet H h s atj g.fresh ne y
      rw [k]
      exact preserve_range a (Ne.symm ne) y (x U h) (x _ (h.off j)) ⟨u,d⟩
    push Not at y
    obtain ⟨b,rfl⟩ := y
    exact child_range H h s atj g.fresh x

theorem score_ranges (H : Growth p) (Q : Priority p) (s : Ancestral S) (m : i ∈ S) :
    (Bottom S i → 3/100 ≤ score Q S i ∧ score Q S i ≤ 1/10) ∧
    (¬ Bottom S i → -1 ≤ score Q S i ∧ score Q S i ≤ -1/10) := by
  have a : Ancestral (Q.order S).toFinset := by rw [Q.as_set]; exact s
  have v := vacant_iff (i:=i) a
  rw [Q.as_set] at v
  have d := pay_ranges H s ((Q.sorted S).parents H) a (by rw [Q.as_set]) (Q.mem.mpr m)
    S (TailOf.all _)
  have eq := pay_row H (Q.mem.mpr m)
  rw [Q.as_set] at eq
  rw [eq] at d
  unfold score
  constructor
  · intro e
    obtain ⟨x,y⟩ := (d.1 (v.mpr e)).1 m
    constructor <;> linarith
  intro e
  have z := d.2 (fun t => e (v.mp t))
  have u := z.2.2 (Or.inl m)
  constructor <;> linarith [z.1.1]

theorem verified_slopes (H : Growth p) (X : LocalTests p) : SlopeBounds p (1/100) := by
  refine ⟨by norm_num,?_,?_,fun Q _ s _ m => branch_bound_from_tests H X Q s m⟩
  · intro Q S s i m
    have g := score_ranges H Q s m
    constructor
    · intro h
      by_contra a
      linarith [(g.2 a).2]
    intro a
    linarith [(g.1 a).1]
  intro Q S s i m
  have g := score_ranges H Q s m
  rw [abs_le]
  by_cases e : Bottom S i
  · constructor <;> linarith [(g.1 e).1,(g.1 e).2]
  exact ⟨(g.2 e).1,by linarith [(g.2 e).2]⟩

#print axioms score_ranges
#print axioms verified_slopes
end
end Ties
