import Bracket

/-! A single free edge can be adjusted without changing any of
the previous tests. -/
namespace Ties
open Finset Real
noncomputable section
variable {p q : Word → ℝ} {i j a : Word} {b c : Bool} {S : Finset Word} {l : List Word}

lemma add_congr_price (C : State) (e : p j = q j) (f : bonus p j = bonus q j) :
    addSplit p 0 C j = addSplit q 0 C j := by
  funext x
  simp only [addSplit,evalPath,pathInput,leaf,children,f,e]

theorem sweep_congr_price (e : ∀ j ∈ l, p j = q j ∧ bonus p j = bonus q j) (C : State) :
    sweep p 0 C l = sweep q 0 C l := by
  induction l generalizing C with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨x,y⟩ := e _ List.mem_cons_self
    rw [sweep_cons,sweep_cons,add_congr_price _ x y]
    exact ih (fun _ m => e _ (List.mem_cons_of_mem _ m)) _

theorem cost_congr_price (H : Growth p) (e : ∀ j ∈ S, p j = q j ∧ bonus p j = bonus q j) :
    cost p S = cost q S := by
  let l := (Priority.basic p).order S
  let u := (Priority.basic q).order S
  have hu : Sorted p u := by
    have a := (Priority.basic q).sorted S
    refine ⟨a.1,List.Pairwise.imp_of_mem ?_ a.2⟩
    intro i j x y z
    rw [(e i ((Priority.basic q).mem.mp x)).1,(e j ((Priority.basic q).mem.mp y)).1]
    exact z
  have g (j) (m : j ∈ u) := e j ((Priority.basic q).mem.mp m)
  refine (price_independent H 0 0 ((Priority.basic p).sorted S) hu
    (fun _ => (Priority.mem _).trans (Priority.mem _).symm)).trans ?_
  change (surplus p 0 u).1 = (surplus q 0 u).1
  rw [surplus,surplus,sweep_congr_price g]
  congr 1
  apply sum_congr rfl
  intro j m
  obtain ⟨a,b⟩ := g j (List.mem_toFinset.mp m)
  simp only [freeTerm,children,leaf,a,b]

def reprice (p : Word → ℝ) (i : Word) (b : Bool) (t : ℝ) (a : Word) :=
  if (i++[b]) <+: a then p a * (t*p i/p (i++[b])) else p a

lemma reprice_edge (H : Growth p) (i b t) :
    reprice p i b t (i++[b]) = t*p i := by
  rw [reprice,ite_eq_left (List.prefix_refl _),mul_div_cancel₀ _ (H.pos _).ne']

lemma reprice_fixed (p i b t) (h : ¬(i++[b]) <+: a) :
    p a = reprice p i b t a ∧ bonus p a = bonus (reprice p i b t) a := by
  have u : ¬(i++[b]) <+: a.dropLast := fun e => h (e.trans (List.dropLast_prefix _))
  simp [reprice,bonus,h,u]

lemma previous (e : j <+: i++[b]) (h : j ≠ i++[b]) : j <+: i :=
  depth_order e (List.prefix_append i [b]) (by
    have k := (earlier_iff.mpr ⟨e,h⟩).2
    simp only [List.length_append,List.length_singleton] at k
    omega)

lemma grow_reprice (H : Growth p) (i b) {t : ℝ} (ht : t ∈ Set.Icc (5/2:ℝ) 5) :
    Growth (reprice p i b t) := by
  have pos : 0 < t := by linarith [ht.1]
  have sc := div_pos (mul_pos pos (H.pos i)) (H.pos (i++[b]))
  have both (a c) : reprice p i b t a ≤ 2/5 * reprice p i b t (a++[c]) ∧
      reprice p i b t (a++[c]) ≤ 5 * reprice p i b t a := by
    by_cases e : (i++[b]) <+: a
    · have f := e.trans (List.prefix_append a [c])
      simp only [reprice,e,f,ite_true,← mul_assoc]
      exact ⟨mul_le_mul_of_nonneg_right (H.lower _ _) sc.le,
        mul_le_mul_of_nonneg_right (H.upper _ _) sc.le⟩
    rw [←(reprice_fixed p i b t e).1]
    by_cases z : (i++[b]) <+: a++[c]
    · have eq : i++[b] = a++[c] := Classical.byContradiction fun ne => e (previous z ne)
      obtain ⟨rfl,rfl⟩ : i=a ∧ b=c := by simpa using eq
      rw [reprice_edge H]
      exact ⟨by nlinarith [ht.1,H.pos i],mul_le_mul_of_nonneg_right ht.2 (H.pos i).le⟩
    rw [←(reprice_fixed p i b t z).1]
    exact ⟨H.lower _ _,H.upper _ _⟩
  refine ⟨?_,fun a c => (both a c).1,fun a c => (both a c).2⟩
  intro a
  unfold reprice
  split
  · exact mul_pos (H.pos _) sc
  · exact H.pos _

theorem varying_edge (H : Growth p) (i b) : Varies (reprice p i b) (Set.Icc (5/2:ℝ) 5) := by
  refine ⟨fun _ e => grow_reprice H _ _ e,?_⟩
  intro a
  by_cases e : i++[b] <+: a
  · simp only [reprice,e,ite_true]
    exact continuousOn_const.mul ((continuousOn_id.mul continuousOn_const).div_const _)
  simp only [reprice,e,ite_false]
  exact continuousOn_const

#print axioms cost_congr_price
#print axioms varying_edge
end
end Ties
