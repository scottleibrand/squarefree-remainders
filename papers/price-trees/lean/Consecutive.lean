import Groups

/-! Swapping a selected pair preserves the order on either side of it
and acts trivially when one split is absent. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {I : Type}
namespace Groups
variable (G : Groups p I) {S : Finset Word} {i : I}

def Solo (S : Finset Word) (i : I) :=
  ∀ j, G.site (j,false) ∈ S → G.site (j,true) ∈ S → j = i

theorem site_class {x : Word} (e : G.label x = G.label (G.site (i,false))) :
    x = G.site (i,false) ∨ x = G.site (i,true) := by
  rcases G.classify e with h|⟨j,a,b,f,g⟩
  · exact Or.inl h
  have h : i = j := congrArg Prod.fst (G.disjoint g)
  subst j
  cases a
  · exact Or.inl f
  · exact Or.inr f

lemma by_label (α : I → Bool) {x y : Word} (e : G.label x < G.label y) :
    (G.rule α).key x < (G.rule α).key y :=
  Prod.Lex.lt_iff.mpr (Or.inl e)

lemma by_bit (α : I → Bool) (i : I) :
    (G.rule α).key (G.site (i,α i)) < (G.rule α).key (G.site (i,!α i)) := by
  apply Prod.Lex.lt_iff.mpr
  refine Or.inr ⟨G.same_label _ _ _,?_⟩
  change G.flag α (G.site (i,α i)) < G.flag α (G.site (i,!α i))
  rw [flag_at,flag_at]
  cases α i <;> decide

theorem place (α : I → Bool) (hi : ∀ b, G.site (i,b) ∈ S) :
    let c := G.label (G.site (i,false))
    (G.rule α).order S =
      (G.rule α).order (S.filter (fun x => G.label x < c)) ++
      G.site (i,α i)::G.site (i,!α i)::(G.rule α).order (S.filter (fun x => c < G.label x)) := by
  intro c
  let Q := G.rule α
  let A := S.filter (fun x => G.label x < c)
  let B := S.filter (fun x => c < G.label x)
  have lo {u} (hu : u ∈ Q.order A) : G.label u < c := (mem_filter.mp (Q.mem.mp hu)).2
  have up {u} (hu : u ∈ Q.order B) : c < G.label u := (mem_filter.mp (Q.mem.mp hu)).2
  have l (b) : G.label (G.site (i,b)) = c := G.same_label i b false
  symm
  apply Q.unique
  · refine List.pairwise_append.mpr ⟨Q.inc A,List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨?_,Q.inc B⟩⟩,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|e
      · exact G.by_bit _ _
      · apply G.by_label; rw [l]; exact up e
    · intro y hy
      apply G.by_label; rw [l]; exact up hy
    · intro x hx y hy
      apply G.by_label
      simp only [List.mem_cons] at hy
      rcases hy with rfl|rfl|h
      · rw [l]; exact lo hx
      · rw [l]; exact lo hx
      · exact (lo hx).trans (up h)
  intro a
  simp only [List.mem_append,List.mem_cons,Priority.mem,mem_filter]
  constructor
  · rintro (h|rfl|rfl|h)
    · exact h.1
    · exact hi _
    · exact hi _
    · exact h.1
  · intro ha
    rcases lt_trichotomy (G.label a) c with u|u|u
    · exact Or.inl ⟨ha,u⟩
    · have H := G.site_class u
      cases α i <;> simp only [Bool.not_true,Bool.not_false] <;> tauto
    · exact Or.inr (Or.inr (Or.inr ⟨ha,u⟩))

theorem adjacent (solo : G.Solo S i)
    (hi : ∀ b, G.site (i,b) ∈ S) :
    ∃ l s : List Word, ∀ α : I → Bool, (G.rule α).order S =
      l ++ G.site (i,α i)::G.site (i,!α i)::s := by
  let c := G.label (G.site (i,false))
  let A := S.filter (fun x => G.label x < c)
  let B := S.filter (fun x => c < G.label x)
  let β : I → Bool := fun _ => false
  refine ⟨(G.rule β).order A,(G.rule β).order B,fun α => ?_⟩
  have left : (G.rule α).order A = (G.rule β).order A := by
    apply G.order_same
    intro j a b
    obtain ⟨a,e⟩ := mem_filter.mp a
    have r := solo j a (mem_filter.mp b).1
    subst j
    exact (lt_irrefl _ e).elim
  have right : (G.rule α).order B = (G.rule β).order B := by
    apply G.order_same
    intro j a b
    obtain ⟨a,e⟩ := mem_filter.mp a
    have r := solo j a (mem_filter.mp b).1
    subst j
    exact (lt_irrefl _ e).elim
  rw [←left,←right]
  exact G.place α hi

end Groups
#print axioms Groups.adjacent
end
end Ties
