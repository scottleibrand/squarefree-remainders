import Tests
import Buffered
import LocalRow

/-! A single priority per trial realizes all of the assigned switches.
Disjointness is only needed on the finite buffers. -/
namespace Ties
open Finset
noncomputable section
variable {p : Word → ℝ} {W V : Finset Word} {m n B D L : ℕ}
  {C : Plan p W m n B D}

abbrev Slot (W : Finset Word) (m : ℕ) := ↥W × Fin m

def baseAt (C : Plan p W m n B D) (z : Slot W m) := anchor C z.1 z.2
def point (C : Plan p W m n B D) (z : Slot W m) := center p (baseAt C z) B D

structure Layout (C : Plan p W m n B D) where
  G : Groups p (Slot W m)
  marked : ∀ z, PairAt p (point C z) D (G.site (z,false)) (G.site (z,true))

lemma pair_exists {v : Word} (h : Tied p D v) : ∃ x y, PairAt p v D x y := by
  obtain ⟨x,y,hx,hy,ne,e⟩ := h
  exact ⟨v++x,v++y,ball_mem.mpr ⟨List.prefix_append _ _,by simp [hx]⟩,
    ball_mem.mpr ⟨List.prefix_append _ _,by simp [hy]⟩,
    fun eq => ne (List.append_cancel_left eq),e⟩

lemma PairAt.fits {x y r : Word} (h : PairAt p (center p r B D) D x y) (e : B+D ≤ L) :
    x ∈ ball r L ∧ y ∈ ball r L := by
  have sub : ball (center p r B D) D ⊆ ball r L := by
    intro a ha
    obtain ⟨b,q⟩ := ball_mem.mp ha
    obtain ⟨u,t⟩ := ball_mem.mp (center_mem p r B D)
    exact ball_mem.mpr ⟨u.trans b,by omega⟩
  exact ⟨sub h.xi,sub h.xj⟩

theorem layout_exists (C : Plan p W m n B D) (reach : B+D ≤ L)
    (sep : separated C L) : Nonempty (Layout C) := by
  have e (z : Slot W m) := pair_exists (v:=point C z) (center_selected ((C z.1).marked z.2))
  choose x y hv using e
  let F : Slot W m × Bool → Word := fun a => if a.2 then y a.1 else x a.1
  have inside (a) : F a ∈ ball (baseAt C a.1) L := by
    unfold F
    split
    · exact ((hv _).fits reach).2
    · exact ((hv _).fits reach).1
  have inj : Function.Injective F := by
    rintro ⟨z,b⟩ ⟨u,d⟩ h
    have a := inside (z,b)
    rw [h] at a
    have s := sep z.1 u.1 z.2 u.2 _ a (inside (u,d))
    have eq : z = u := Prod.ext s.1 s.2
    subst u
    cases b <;> cases d
    · rfl
    · exact ((hv z).diff h).elim
    · exact ((hv z).diff h.symm).elim
    · rfl
  exact ⟨⟨F,inj,fun i => (hv i).price⟩,hv⟩

namespace Layout
variable (A : Layout C)

def priority (a : Choice m) := A.G.rule (fun z => a z.2)

theorem inside (h : B+D ≤ L) (z : Slot W m) (b : Bool) :
    A.G.site (z,b) ∈ ball (baseAt C z) L := by
  cases b
  · exact ((A.marked z).fits h).1
  · exact ((A.marked z).fits h).2

theorem solo (h : B+D ≤ L) (sep : separated C L) (z : Slot W m)
    {S : Finset Word} (sub : S ⊆ ball (baseAt C z) L) : A.G.Solo S z := by
  intro u hu _
  have e := sep _ _ _ _ _ (A.inside h u false) (sub hu)
  exact Prod.ext e.1 e.2

theorem isolate (H : Growth p) (z : Slot W m) (a : Choice m) (S : Finset Word)
    (one : A.G.Solo (cut (baseAt C z) S) z) :
    |row p ((A.priority a).order S) (A.G.site (z,false)) -
       A.G.iso (a z.2) z (cut (baseAt C z) S)| ≤ outsideBound B := by
  have q := buffer_error H (r:=baseAt C z) (B:=B) (D:=D)
    (ball_mem.mp (A.marked z).xi).1 ((A.priority a).order S)
  rw [Priority.restrict_order] at q
  have eq := A.G.order_same _ (fun y : Slot W m => a y.2) (fun _ => a z.2)
    (fun u x y => congrArg (fun b : Slot W m => a b.2) (one u x y))
  rw [Groups.iso,←eq]
  exact q

end Layout
#print axioms layout_exists
#print axioms Layout.isolate
end
end Ties
