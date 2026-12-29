import Access

/-! The marginal surplus for a new bottom split may be evaluated
in the middle of the price order. -/
namespace Ties
open Finset Real
noncomputable section
variable {p : Word → ℝ} {C E : State} {w j : Word} {l s : List Word} {b : ℝ}

lemma Changes.cap {t : ℝ} {D E : ℕ → ℝ} (h : Changes t D E) (ht : 0 < t)
    (e : ∀ k, D k ≤ b) : ∀ k, E k ≤ b := by
  intro k
  rcases h k with eq|⟨m,x,eq⟩
  · exact eq.le.trans (e k)
  rw [eq]
  rcases le_total (x + D k - D m) x with u|u
  · linarith [(soft_mono ht).monotone u,e m]
  linarith [soft_short ht u,e k]

lemma Along.finish (H : Growth p) (a : Along w C E)
    (u : ∀ j ∈ s, ¬w <+: j ∧ ¬earlier j w)
    (h : ∀ k, change w C E k ≤ b) :
    Along w (sweep p 0 C s) (sweep p 0 E s) ∧
    sweep p 0 E s w = E w ∧ ∀ k, change w (sweep p 0 C s) (sweep p 0 E s) k ≤ b := by
  induction s generalizing C E with
  | nil => exact ⟨a,rfl,h⟩
  | cons j s ih =>
    obtain ⟨x,y⟩ := u j List.mem_cons_self
    obtain ⟨na,v,m⟩ := ih (a.add _ x) (fun t e => u t (List.mem_cons_of_mem _ e))
      ((a.schedule p x y).cap (H.pos j) h)
    exact ⟨na,v.trans (away _ _ _ x),m⟩

lemma Along.diff (h : Along w C E) (u : w ∉ l)
    (e : ∀ a, a ∉ l → a ≠ w → C a = 0 ∧ E a = 0) :
    (∑ a ∈ l.toFinset, E a) - ∑ a ∈ l.toFinset, C a = delta w w.length C E 0 := by
  let T := sectionAt w 0 w.length
  let f := fun a => E a - C a
  have o : w ∉ T := fun g => lt_irrefl _ (((mem_section le_rfl).mp g).1.2)
  have z : w ∉ l.toFinset ∪ T := by simp [u,o]
  have r : ∑ a ∈ l.toFinset, f a = ∑ a ∈ l.toFinset ∪ T, f a := by
    apply sum_subset subset_union_left
    intro a g m
    obtain ⟨c,d⟩ := e a (fun b => m (List.mem_toFinset.mpr b)) (fun t => z (t ▸ g))
    exact sub_eq_zero.mpr (d.trans c.symm)
  have v : ∑ a ∈ T, f a = ∑ a ∈ l.toFinset ∪ T, f a := by
    apply sum_subset subset_union_right
    intro a g m
    apply sub_eq_zero.mpr
    apply h
    intro b
    exact m ((mem_section le_rfl).mpr ⟨earlier_iff.mpr ⟨b,fun t => z (t ▸ g)⟩,Nat.zero_le _⟩)
  rw [delta,part_sum le_rfl,part_sum le_rfl,←sum_sub_distrib,←sum_sub_distrib]
  exact r.trans v.symm

theorem insertion_cap (H : Growth p) (u : w ∉ l++s)
    (side : ∀ j ∈ s, ¬w <+: j ∧ ¬earlier j w)
    (e : ∀ k, gain (p w) (bonus p w + (part (sweep p 0 0 l) w k w.length).1) ≤ p w) :
    (surplus p 0 (l++w::s)).1 ≤ (surplus p 0 (l++s)).1 := by
  let C := sweep p 0 0 l
  let E := addSplit p 0 C w
  have init : Along w C E := fun _ g => away _ _ _ g
  have g : ∀ k, change w C E k ≤ p w - gain (p w) (bonus p w) := by
    rw [show change w C E = _ from initial_change p w C]
    exact fun k => sub_le_sub (e k) le_rfl
  obtain ⟨a,d,m⟩ := init.finish H side g
  have z (i) (out : i ∉ l++s) (ne : i ≠ w) :
      sweep p 0 C s i = 0 ∧ sweep p 0 E s i = 0 := by
    have v : i ∉ l++w::s := by simpa only [List.mem_append,List.mem_cons,ne,false_or] using out
    exact ⟨by simpa only [sweep_append] using absent_zero p 0 (C:=0) rfl out,
      by simpa only [sweep_append,sweep_cons] using absent_zero p 0 (C:=0) rfl v⟩
  have v := m 0
  rw [change,←a.diff u z,Prod.fst_sub] at v
  have eq : (l++w::s).toFinset = insert w (l++s).toFinset := by ext; simp
  have adj : (freeTerm p 0 w + sweep p 0 E s w).1 = gain (p w) (bonus p w) - p w := by
    rw [d,show E w = _ from at_birth p 0 C w]
    simp only [Prod.fst_add,Prod.fst_sub,freeTerm,children,leaf,pushSoft,gain]
    ring
  rw [surplus,surplus,eq,sum_insert (by simpa using u),sweep_append,sweep_append,sweep_cons,
    Prod.fst_add,adj,sum_add_distrib,sum_add_distrib,Prod.fst_add,Prod.fst_add]
  linarith

#print axioms insertion_cap
end
end Ties
