import PayRange

/-! Preservation of the sharper bound under ordinary updates. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {S U : Finset Word} {j i : Word} {l : List Word}
  {x y g : ℝ}

lemma crosses (a : Ancestral (l++[j]).toFinset) (ne : i ≠ j)
    (b : ∀ c, j ≠ i++[c]) (e : i <+: j) :
    ∃ c, i++[c] ∈ l ∧ i++[c] <+: j := by
  obtain ⟨d,rfl⟩ := e
  cases d with
  | nil => simp at ne
  | cons c d =>
    have e : i++[c] <+: i++c::d := by simp
    have h := (a (i++c::d) (by simp)).2 (i++[c]) List.nil_prefix e
    exact ⟨c,(List.mem_append.mp (List.mem_toFinset.mp h)).resolve_right
      (fun f => b c (List.mem_singleton.mp f).symm),e⟩

lemma preserve_tight (a : Ancestral (l++[j]).toFinset) (ne : i ≠ j) (b : ∀ c, j ≠ i++[c])
    (e : Tight i (l++[j]) U) : Tight i l U ∧ Tight i l (offPath U j) := by
  rcases e with h|⟨c,h,m⟩
  · refine ⟨Or.inl h,?_⟩
    by_cases g : i <+: j
    · obtain ⟨c,y,z⟩ := crosses a ne b g
      exact Or.inr ⟨c,y,fun t => (mem_filter.mp t).2 z⟩
    exact Or.inl (mem_filter.mpr ⟨h,g⟩)
  have d := (List.mem_append.mp h).resolve_right (fun f => b c (List.mem_singleton.mp f).symm)
  exact ⟨Or.inr ⟨c,d,m⟩,Or.inr ⟨c,d,fun z => m (mem_filter.mp z).1⟩⟩

lemma preserve_range (a : Ancestral (l++[j]).toFinset) (ne : i ≠ j) (b : ∀ c, j ≠ i++[c])
    (x₁ : RangeAt i l U x) (y₁ : RangeAt i l (offPath U j) y) (w : 0 ≤ g ∧ g ≤ 1) :
    RangeAt i (l++[j]) U (g*x+(1-g)*y) := by
  constructor
  · intro v
    have vl : Vacant i l := fun c e => v c (List.mem_append_left _ e)
    have no : ¬ i <+: j := by
      intro h
      obtain ⟨c,u,_⟩ := crosses a ne b h
      exact vl c u
    constructor
    · intro m
      exact mix_interval ((x₁.1 vl).1 m) ((y₁.1 vl).1 (mem_filter.mpr ⟨m,no⟩)) w
    intro m
    rw [(x₁.1 vl).2 m,(y₁.1 vl).2 (fun e => m (mem_filter.mp e).1)]
    ring
  intro n
  have nl : ¬ Vacant i l := fun v => n (fun c m =>
    (List.mem_append.mp m).elim (v c) (fun f => b c (List.mem_singleton.mp f).symm))
  obtain ⟨u,k,t⟩ := x₁.2 nl
  obtain ⟨v,o,z⟩ := y₁.2 nl
  refine ⟨mix_interval u v w,?_,?_⟩
  · intro h
    have no : ¬Filled i l := fun f => h (fun c => List.mem_append_left _ (f c))
    exact (mix_interval ⟨k no,u.2⟩ ⟨o no,v.2⟩ w).1
  intro e
  obtain ⟨c,d⟩ := preserve_tight a ne b e
  exact (mix_interval ⟨u.1,t c⟩ ⟨v.1,z d⟩ w).2

lemma child_range (H : Growth p) (h : TailOf S U) (s : Ancestral S)
    {b : Bool} (m : i++[b] ∈ S) (fr : i++[b] ∉ l)
    (F : ∀ V, TailOf S V → RangeAt i l V (pay p i l V)) :
    RangeAt i (l++[i++[b]]) U (pay p i (l++[i++[b]]) U) := by
  refine ⟨fun e => (not_vacant _ _ _ e).elim,fun _ => ?_⟩
  have x := F U h
  have y := F _ (h.off (i++[b]))
  by_cases v : Vacant i l
  · rcases pay_child H h s m fr with ⟨k,e⟩|⟨m',g,u,t,e⟩
    · rw [e]
      exact Past.mid (by rw [(x.1 v).2 k]; ring)
    rw [e]
    exact past_first m' v (x.1 v) (y.1 v) u t
  have no : ¬ Filled i l := fun f => fr (f b)
  have fill := filled_after v fr
  have x' := x.2 v
  have y' := y.2 v
  rcases pay_child H h s m fr with ⟨_,e⟩|⟨_,g,u,t,e⟩
  · rw [e]
    exact Past.short (sub_nonneg.mpr (x'.2.1 no)) (by linarith [x'.1.2,log_two_gt_d9]) fill
  rw [e]
  obtain ⟨d,a⟩ := second_child_range u t x'.1 ⟨y'.2.1 no,y'.1.2⟩
  exact Past.short d a fill

#print axioms preserve_range
#print axioms child_range
end
end Ties
