import RowGap

/-! A price priority refines the weak order of prices. All restrictions
use the induced order. There is no change of priority as a function of
the size of the active set. -/
namespace Ties
open Finset
noncomputable section

def Sorted (p : Word → ℝ) (l : List Word) : Prop :=
  l.Nodup ∧ l.Pairwise (fun i j => p i ≤ p j)

abbrev Label := (ℝ ×ₗ Word) ×ₗ Bool

structure Priority (p : Word → ℝ) where
  key : Word → Label
  inject : Function.Injective key
  refine : ∀ a b, key a < key b → p a ≤ p b

variable {p : Word → ℝ}
namespace Priority
variable (Q : Priority p) {S T : Finset Word} {l : List Word} {a : Word}

def InOrder (l : List Word) := l.Pairwise (fun i j => Q.key i < Q.key j)

theorem exists_order (S : Finset Word) : ∃ l : List Word, l.toFinset = S ∧ Q.InOrder l := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|ne
    · exact ⟨[],by simp [e],List.Pairwise.nil⟩
    obtain ⟨a,ha,min⟩ := S.exists_min_image Q.key ne
    obtain ⟨l,hl,inc⟩ := ih (S.erase a) (erase_ssubset ha)
    refine ⟨a::l,by rw [List.toFinset_cons,hl,insert_erase ha],List.pairwise_cons.mpr ⟨?_,inc⟩⟩
    intro b hb
    have h := List.mem_toFinset.mpr hb
    rw [hl,mem_erase] at h
    exact lt_of_le_of_ne (min b h.2) (fun e => h.1 (Q.inject e.symm))

def order (S : Finset Word) := Classical.choose (Q.exists_order S)

@[simp] theorem as_set (S : Finset Word) : (Q.order S).toFinset = S :=
  (Classical.choose_spec (Q.exists_order S)).1
theorem inc (S : Finset Word) : Q.InOrder (Q.order S) :=
  (Classical.choose_spec (Q.exists_order S)).2

@[simp] theorem mem : a ∈ Q.order S ↔ a ∈ S := by rw [← List.mem_toFinset,Q.as_set]

theorem nodup (h : Q.InOrder l) : l.Nodup :=
  List.Pairwise.imp (fun e eq => (ne_of_lt e) (congrArg Q.key eq)) h

theorem sorted (S : Finset Word) : Sorted p (Q.order S) :=
  ⟨Q.nodup (Q.inc _),List.Pairwise.imp (fun e => Q.refine _ _ e) (Q.inc _)⟩

theorem unique (h : Q.InOrder l) (e : ∀ a, a ∈ l ↔ a ∈ S) : l = Q.order S :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (a.not_ge b.le).elim)
    h (Q.inc _) ((List.perm_ext_iff_of_nodup (Q.nodup h) (Q.sorted S).1).mpr
      (fun a => (e a).trans Q.mem.symm))

theorem same (R : Priority p)
    (h : ∀ a ∈ S, ∀ b ∈ S, Q.key a < Q.key b → R.key a < R.key b) :
    Q.order S = R.order S := by
  apply R.unique _ (fun _ => Q.mem)
  exact List.Pairwise.imp_of_mem (fun ea eb lt => h _ (Q.mem.mp ea) _ (Q.mem.mp eb) lt) (Q.inc S)

theorem filter (h : S ⊆ T) :
    (Q.order T).filter (fun a => decide (a ∈ S)) = Q.order S := by
  apply Q.unique (List.Pairwise.filter _ (Q.inc T))
  intro a
  simp only [List.mem_filter,Q.mem,decide_eq_true_eq]
  exact ⟨And.right,fun e => ⟨h e,e⟩⟩

theorem restrict_order (r : Word) (S : Finset Word) :
    branch r (Q.order S) = Q.order (cut r S) := by
  apply Q.unique (List.Pairwise.filter _ (Q.inc S))
  intro a
  simp

def basic (p : Word → ℝ) : Priority p where
  key := fun a => toLex (toLex (p a,a),false)
  inject := by intro a b; simp
  refine := by
    intro a b h
    simp only [Prod.Lex.lt_iff,ofLex_toLex] at h
    rcases h with (h|h)|h
    · exact h.le
    · exact h.1.le
    · exact (congrArg (fun x => (ofLex x).1) h.1).le

end Priority
#print axioms Priority.sorted
#print axioms Priority.restrict_order
end
end Ties
