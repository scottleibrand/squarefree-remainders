import Priority

/-! Every chosen pair is a two-item block at its own price. The last
key bit only orders that block. -/
namespace Ties
open Finset Function
noncomputable section

structure Groups (p : Word → ℝ) (I : Type) where
  site : I × Bool → Word
  disjoint : Injective site
  price : ∀ i, p (site (i,false)) = p (site (i,true))

variable {p : Word → ℝ} {I : Type}
namespace Groups
variable (G : Groups p I) {x y : Word} {i : I}

def tag (x : Word) := partialInv G.site x
def name (x : Word) := match G.tag x with
  | none => x
  | some (u,_) => G.site (u,false)

def label (x : Word) : ℝ ×ₗ Word := toLex (p x,G.name x)

def flag (α : I → Bool) (x : Word) := match G.tag x with
  | none => false
  | some (u,b) => b ^^ α u

def key (α : I → Bool) (x : Word) : Label := toLex (G.label x,G.flag α x)

@[simp] lemma tag_at (i : I) (b : Bool) : G.tag (G.site (i,b)) = some (i,b) :=
  partialInv_left G.disjoint _

lemma tag_eq {b : Bool} (e : G.tag x = some (i,b)) : G.site (i,b) = x :=
  (G.disjoint.isPartialInv _ _).mp e

@[simp] lemma name_at (i : I) (b : Bool) : G.name (G.site (i,b)) = G.site (i,false) := by
  simp [name]

@[simp] lemma flag_at (α : I → Bool) (i : I) (b : Bool) :
    G.flag α (G.site (i,b)) = (b ^^ α i) := by simp [flag]

lemma label_eq (e : G.label x = G.label y) : G.name x = G.name y :=
  congrArg (fun z => (ofLex z).2) e

lemma same_label (i : I) (a b : Bool) : G.label (G.site (i,a)) = G.label (G.site (i,b)) := by
  cases a <;> cases b <;> simp [label,G.price]

lemma classify (e : G.label x = G.label y) :
    x = y ∨ ∃ i a b, x = G.site (i,a) ∧ y = G.site (i,b) := by
  have h := G.label_eq e
  cases ex : G.tag x with
  | none =>
    rw [name,ex] at h
    cases ey : G.tag y with
    | none =>
      rw [name,ey] at h
      exact Or.inl h
    | some pair =>
      obtain ⟨i,b⟩ := pair
      rw [name,ey] at h
      exact Or.inr ⟨i,false,b,h,(G.tag_eq ey).symm⟩
  | some pair =>
    obtain ⟨i,a⟩ := pair
    rw [name,ex] at h
    cases ey : G.tag y with
    | none =>
      rw [name,ey] at h
      exact Or.inr ⟨i,a,false,(G.tag_eq ex).symm,h.symm⟩
    | some pair =>
      obtain ⟨j,b⟩ := pair
      rw [name,ey] at h
      have eq : i = j := congrArg Prod.fst (G.disjoint h)
      subst j
      exact Or.inr ⟨i,a,b,(G.tag_eq ex).symm,(G.tag_eq ey).symm⟩

theorem priority (α : I → Bool) : Injective (G.key α) := by
  intro a b h
  have eq : G.label a = G.label b := congrArg (fun k => (ofLex k).1) h
  have ef : G.flag α a = G.flag α b := congrArg (fun k => (ofLex k).2) h
  rcases G.classify eq with e|⟨i,c,d,rfl,rfl⟩
  · exact e
  simp only [flag_at,Bool.xor_left_inj] at ef
  rw [ef]

def rule (α : I → Bool) : Priority p where
  key := G.key α
  inject := G.priority α
  refine := by
    intro a b h
    simp only [key,label,Prod.Lex.lt_iff,ofLex_toLex] at h
    rcases h with (h|h)|h
    · exact h.le
    · exact h.1.le
    · exact (congrArg (fun x => (ofLex x).1) h.1).le

theorem order_same (S : Finset Word) (α β : I → Bool)
    (h : ∀ i, G.site (i,false) ∈ S → G.site (i,true) ∈ S → α i = β i) :
    (G.rule α).order S = (G.rule β).order S := by
  apply Priority.same
  intro a ha b hb lt
  change G.key β a < G.key β b
  change G.key α a < G.key α b at lt
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex] at lt ⊢
  refine lt.imp_right (fun t => ⟨t.1,?_⟩)
  rcases G.classify t.1 with rfl | ⟨i,c,d,rfl,rfl⟩
  · exact (lt_irrefl _ t.2).elim
  have e := t.2
  rw [flag_at,flag_at] at e ⊢
  cases c <;> cases d
  · exact (lt_irrefl _ e).elim
  · rwa [←h i ha hb]
  · rwa [←h i hb ha]
  · exact (lt_irrefl _ e).elim

end Groups
#print axioms Groups.priority
#print axioms Groups.order_same
end
end Ties
