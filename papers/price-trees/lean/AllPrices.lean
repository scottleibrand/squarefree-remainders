import LastSite

/-! Prices for any nested collection of tests at an arbitrary
root. Submodularity retains all tests skipped by the collection.
Every initial trunk has at most the cost of the test above it. -/
namespace Ties
open Finset
noncomputable section
variable {r w : Word} {V S : Finset Word} {C : Set (Finset Word)}
  {p q : Word → ℝ}

structure Calibrated (p : Word → ℝ) (r : Word) (V : Finset Word)
    (C : Set (Finset Word)) : Prop where
  grows : Growth p
  root : p r = 1
  connector : r ≠ [] → bonus p r = Real.log 2 / 5
  trunk : ∀ T ⊆ V, Rooted r T → ∀ U ⊆ T, U.Nonempty →
    (∀ x ∈ U, ∀ y ∈ T, y ∉ U → x <+: y) → cost p U ≤ cost p T
  whole : cost p V = cost p {r}
  chain : ∀ T ∈ C, T.Nonempty → cost p T = cost p {r}

lemma Calibrated.floor (a : Calibrated p r V C)
    (T) (e : T ⊆ V) (t : Rooted r T) (u : T.Nonempty) : cost p {r} ≤ cost p T := by
  apply a.trunk T e t _ (singleton_subset_iff.mpr (t.here u)) (singleton_nonempty _)
  intro x m y n _
  rw [mem_singleton.mp m]
  exact (t _ n).1

lemma base_price (r : Word) : ∃ p, Growth p ∧ p r = 1 ∧
    (r ≠ [] → bonus p r = Real.log 2 / 5) := by
  let p := fun a : Word => (5:ℝ)^a.length / 5^r.length
  have f (a) (b : Bool) : p (a++[b]) = 5*p a := by
    simp only [p,List.length_append,List.length_singleton,pow_succ']
    ring
  have u (a) : 0 < p a := by unfold p; positivity
  have one : p r = 1 := div_self (by positivity)
  refine ⟨p,⟨u,?_,fun a b => (f a b).le⟩,one,?_⟩
  · intro a b
    rw [f]; linarith [u a]
  intro ne
  rw [bonus,ite_eq_right ne]
  have v : 5 * p r.dropLast = 1 := by
    rw [← one]
    unfold p
    rw [List.length_dropLast,←mul_div_assoc,←pow_succ']
    rw [Nat.sub_add_cancel (List.length_pos_iff.mpr ne)]
  rw [show p r.dropLast = 1/5 by linarith]
  ring

theorem all_prices (h : Rooted r V) (v : V.Nonempty)
    (ok : ∀ S ∈ C, S ⊆ V ∧ Rooted r S) (n : Nested C) :
    ∃ p, Calibrated p r V C := by
  induction V using Finset.strongInductionOn generalizing C with
  | _ V ih =>
    by_cases g : V = {r}
    · subst V
      obtain ⟨p,hp,u,link⟩ := base_price r
      have only (T : Finset Word) (e : T ⊆ {r}) (t : Rooted r T) (a : T.Nonempty) : T = {r} :=
        Subset.antisymm e (singleton_subset_iff.mpr (t.here a))
      refine ⟨p,hp,u,link,?_,rfl,
        fun T e a => congrArg (cost p) (only T (ok _ e).1 (ok _ e).2 a)⟩
      intro T e t U u ne _
      obtain ⟨x,hx⟩ := ne
      exact (congrArg (cost p) (Subset.antisymm u
        (e.trans (singleton_subset_iff.mpr (mem_singleton.mp (e (u hx)) ▸ hx))))).le
    obtain ⟨i,b,m,ne,bot,k,z⟩ := last_site h v g ok n
    let w := i++[b]
    let A := V.erase w
    have a := h.erase bot
    have e : r ∈ A := mem_erase.mpr ⟨Ne.symm ne,h.here v⟩
    let D := {S | S ∈ C ∧ S ≠ V}
    obtain ⟨p,f⟩ := ih A (erase_ssubset m) a ⟨r,e⟩ (C:=D)
      (fun T t => ⟨z T t.1 t.2,(ok _ t.1).2⟩) (fun T t U u => n T t.1 U u.1)
    obtain ⟨q,hq,c,y⟩ := set_price f.grows k (b:=b) (by
      intro j hj t
      obtain ⟨x,u⟩ := mem_erase.mp hj
      exact x (bot _ u t).symm)
    rw [insert_erase m] at c
    have fixed (T : Finset Word) (u : T ⊆ A) : cost q T = cost p T :=
      (cost_congr_price f.grows (fun _ j => y _ (u j))).symm
    have eq := fixed {r} (singleton_subset_iff.mpr e)
    have whole : cost q V = cost q {r} := c.trans (f.whole.trans eq.symm)
    refine ⟨q,hq,(y _ e).1.symm.trans f.root,
      fun nr => (y _ e).2.symm.trans (f.connector nr),?_,whole,?_⟩
    · intro T tv ht U ut nu tr
      by_cases hit : w ∈ U
      · have su : T ⊆ U := by
          intro j hj
          by_contra no
          exact no (bot _ (tv hj) (tr w hit j hj no) ▸ hit)
        exact (congrArg (cost q) (Subset.antisymm ut su)).le
      have ua : U ⊆ A := fun j hj => mem_erase.mpr ⟨fun g => hit (g ▸ hj),tv (ut hj)⟩
      have le := submodular hq ht a
      have lt : cost q U ≤ cost q (T ∩ A) := by
        rw [fixed U ua,fixed _ inter_subset_right]
        exact f.trunk _ inter_subset_right (ht.inf a) _ (subset_inter ut ua) nu
          (fun x hx y hy => tr x hx y (mem_inter.mp hy).1)
      by_cases u : w ∈ T
      · have top : T ∪ A = V := by
          apply Subset.antisymm (union_subset tv (erase_subset _ _))
          intro j hj
          rcases eq_or_ne j w with rfl|d
          · exact mem_union_left _ u
          exact mem_union_right _ (mem_erase.mpr ⟨d,hj⟩)
        have bottom := (fixed A Subset.rfl).trans c.symm
        change cost q (T ∩ A) + cost q (T ∪ A) ≤ cost q T + cost q A at le
        rw [top,bottom] at le
        exact lt.trans (le_of_add_le_add_right le)
      have sub : T ⊆ A := fun j hj =>
        mem_erase.mpr ⟨fun g => u (g ▸ hj),tv hj⟩
      rwa [inter_eq_left.mpr sub] at lt
    intro T yT eT
    by_cases zT : T = V
    · exact zT.symm ▸ whole
    exact (fixed T (z T yT zT)).trans ((f.chain T ⟨yT,zT⟩ eT).trans eq.symm)

#print axioms all_prices
end
end Ties
