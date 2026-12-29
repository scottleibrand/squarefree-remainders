import Seam

/-! No restriction on the number of seams a finite test may cross. -/
namespace Ties
open Finset Real
noncomputable section
namespace LoopTree
variable {n : ℕ} {p : Word → ℝ} {w a b : Word} {S : Finset Word}

lemma anchor_mem (a : Word) (n : ℕ) : a ∈ hang a (nodes n) :=
  mem_image.mpr ⟨[],nodes_mem.mpr (Nat.zero_le _),List.append_nil _⟩

lemma paid_everywhere (A : Ready p n) (x : Anchor p n a) (e : a ≠ [])
    (s : Rooted a S) : 0 ≤ cost (price p n) S := by
  have G := growth A.G n
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases z : S ⊆ hang a (nodes n)
    · exact (repeated A x).paid A.G G (G.pos _) (anchor_link A x e) A.paid S z s
    obtain ⟨b,m,t,h⟩ := passes_seam A x (anchor_mem _ _) s z
    obtain ⟨u,v,f,g,k,_,d⟩ := s.remove_cut t m
    have nb : b ≠ [] := by intro r; subst b; exact Nat.not_lt_zero _ t.2
    have c := add_nonneg (ih _ u x e g) (ih _ v h nb k)
    exact (c.trans (combine_cost G d)).trans_eq (congrArg (cost _) f.symm)

lemma at_any_site (A : Ready p n) (s : Rooted w S) (v : S.Nonempty) :
    (log 3 - 1)*price p n w ≤ cost (mask w (price p n)) S := by
  have G := growth A.G n
  obtain ⟨a,x,m⟩ := locate A w
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases z : S ⊆ hang a (nodes n)
    · have k := (repeated A x).all A.G G (G.pos _) A.tests
      let Q := Priority.basic (price p n)
      have e := Q.as_set S
      rw [island_value G (Q.sorted S) (fun i y => (s _ (Q.mem.mp y)).1) e]
      exact k w m S (fun i y => mem_cut.mpr ⟨z y,(s i y).1⟩) s v _ (Q.sorted S) e
    obtain ⟨b,mb,t,h⟩ := passes_seam A x m s z
    obtain ⟨u,_,f,g,k,y,d⟩ := s.remove_cut t mb
    have nb : b ≠ [] := by intro r; subst b; exact Nat.not_lt_zero _ t.2
    have c := (ih _ u g y).trans (le_add_of_nonneg_right (paid_everywhere A h nb k))
    have ha i e := (g i e).1
    have hb (j) (e : j ∈ cut b S) : earlier w j :=
      ⟨t.1.trans (k j e).1,t.2.trans_le (k j e).1.length_le⟩
    exact (c.trans (island_add G ha hb d)).trans_eq (congrArg (cost _) f.symm)

theorem tests (A : Ready p n) : LocalTests (price p n) := by
  intro w S s v l g e
  rw [←island_value (growth A.G n) g (fun i y => (s i (e ▸ List.mem_toFinset.mpr y)).1) e]
  exact at_any_site A s v

#print axioms LoopTree.paid_everywhere
#print axioms LoopTree.tests
end LoopTree
end
end Ties
