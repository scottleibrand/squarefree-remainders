import Ladder

/-! Build the comparison cost directly from the priced binary tree. -/
namespace Ties
open Finset
noncomputable section

def cost (p : Word → ℝ) (S : Finset Word) :=
  (surplus p 0 ((Priority.basic p).order S)).1

def Pass (p : Word → ℝ) := ∀ S, Ancestral S → 0 ≤ cost p S

def debt (p : Word → ℝ) (r : Word) (S : Finset Word) :=
  -(sweep p 0 0 ((Priority.basic p).order S) r).1

def linear (p : Word → ℝ) (S : Finset Word) := ∑ a ∈ S, (freeTerm p 0 a).1

variable {p : Word → ℝ} {r : Word} {S R V : Finset Word}

theorem shrink_debt (H : Growth p) (a : Rooted r S) (b : Rooted r R)
    (ne : S.Nonempty) (h : S ⊂ R) :
    debt p r R ≤ 2/5 * debt p r S := by
  unfold debt
  rw [←route_size H _ a ne,←route_size H _ b (ne.mono h.1)]
  exact (route H _ r).shrink _ _ a b ne h

theorem debt_floor (H : Growth p) (a : Rooted r S) (ne : S.Nonempty) :
    p r/(10*5^S.card) ≤ debt p r S := by
  let Q := Priority.basic p
  exact coefficient_floor H (f:=0) (fun w => by simpa using (H.pos w).le)
    (Q.sorted S).1 (Q.mem.mpr (a.here ne)) (by rw [Q.as_set]; exact card_le_card (filter_subset _ _))

def losses (H : Growth p) (r : Word) : Residual Word where
  valid := Rooted r
  d := debt p r
  nn := by
    intro S _
    exact neg_nonneg.mpr (((Safe.zero H).run H (f:=0) (fun w => by simpa using (H.pos w).le)
      ((Priority.basic p).order S)).high r)
  shrink := fun _ _ => shrink_debt H

lemma cut_inter (e : S ⊆ V) (r : Word) : S ∩ cut r V = cut r S := by
  ext a
  simp only [mem_inter,mem_cut]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,e h.1,h.2⟩⟩

lemma debt_project (p : Word → ℝ) (e : S ⊆ V) (r : Word) :
    debt p r (S ∩ cut r V) = debt p r S := by
  rw [cut_inter e,debt,debt,← Priority.restrict_order]
  rw [←projected _ _ r _ r (List.prefix_refl _)]

theorem cost_identity (p : Word → ℝ) (e : S ⊆ V) :
    cost p S = linear p S - ∑ r : ↥V, debt p r.val (S ∩ cut r.val V) := by
  have q : ∑ r ∈ S, debt p r S = ∑ r ∈ V, debt p r S := by
    apply sum_subset e
    intro r _ h
    rw [debt,absent_zero _ _ rfl (fun m => h (Priority.mem _ |>.mp m))]
    simp
  simp only [debt_project p e]
  have g := sum_finset_coe (fun r => debt p r S) V
  have q' : (∑ r : ↥V, debt p r.val S) = ∑ r ∈ S, debt p r S := g.trans q.symm
  rw [q']
  unfold cost linear surplus debt
  rw [Prod.fst_sum,Priority.as_set]
  simp only [Prod.fst_add,sum_add_distrib,sum_neg_distrib,sub_neg_eq_add]

def book (H : Growth p) (h : Pass p) (V : Finset Word) : Ledger Word ↥V where
  legal := fun S => S ⊆ V ∧ Ancestral S
  cost := cost p
  base := linear p
  region := fun r => cut r.val V
  loss := fun r => losses H r.val
  nn := fun S e => h S e.2
  meet := fun _ _ a b => ⟨inter_subset_left.trans a.1,Rooted.inf a.2 b.2⟩
  join := fun _ _ a b => ⟨union_subset a.1 b.1,Rooted.sup a.2 b.2⟩
  modular := by
    intro S R _ _
    unfold linear
    rw [add_comm (∑ _ ∈ S ∩ R, _),sum_union_inter]
  formula := fun _ a => cost_identity p a.1
  localOK := by
    intro v S a
    rw [cut_inter a.1]
    exact rooted_cut a.2 _
  rooted := by
    intro v S R a b
    rw [cut_inter a.1,cut_inter b.1]
    intro cross
    have A : (cut v.val S).Nonempty := by
      by_contra! z; exact cross.1 (by simp [z])
    have B : (cut v.val R).Nonempty := by
      by_contra! z; exact cross.2 (by simp [z])
    exact ⟨_,mem_inter.mpr ⟨(rooted_cut a.2 _).here A,(rooted_cut b.2 _).here B⟩⟩

#print axioms shrink_debt
#print axioms debt_floor
#print axioms cost_identity
end
end Ties
