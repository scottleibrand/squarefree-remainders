import Events
import Mathlib.Algebra.BigOperators.Ring.Finset
noncomputable section
open Finset Equiv
namespace Two
variable {V : Type} [Fintype V] [DecidableEq V]

theorem pad (A B : Finset V) (ha : A.card ≤ 2) (hb : B.card ≤ 2)
    (large : 4 ≤ Fintype.card V) :
    ∃ C : Finset V, A ⊆ C ∧ C.card = 2 ∧ ∀ v ∈ C, v ∈ B → v ∈ A := by
  have h : A ⊆ univ \ (B \ A) := by intro v m; simp [m]
  have h2 : (B \ A).card ≤ 2 := (card_le_card sdiff_subset).trans hb
  obtain ⟨C,inc,sub,size⟩ := exists_subsuperset_card_eq h ha (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ];omega)
  exact ⟨C,inc,size,fun v m vB => by
    have k := (mem_sdiff.mp (sub m)).2
    by_contra bad
    exact k (mem_sdiff.mpr ⟨vB,bad⟩)⟩

theorem mass6 (A B : Finset V) (ha : A.card ≤ 2) (hb : B.card ≤ 2)
    (large : 4 ≤ Fintype.card V)
    (single : ∀ a ∈ A, a ∈ B → ∀ b ∈ A, b ∈ B → a = b) :
    Fintype.card (Perm V) ≤ (event A B).card * 6 := by
  obtain ⟨C,ac,cc,h⟩ := pad A B ha hb large
  obtain ⟨D,bd,dd,k⟩ := pad B C hb cc.le large
  have one : ∀ a ∈ C, a ∈ D → ∀ b ∈ C, b ∈ D → a = b :=
    fun a u v b w z => single a (h a u (k a v u)) (k a v u) b (h b w (k b z w)) (k b z w)
  have sub : event C D ⊆ event A B := fun p hp => (ev ..).mpr fun a m b n =>
    (ev ..).mp hp a (ac m) b (bd n)
  suffices Fintype.card (Perm V) ≤ (event C D).card * 6 from
    this.trans (Nat.mul_le_mul_right _ (card_le_card sub))
  by_cases ex : ∃ x, x ∈ C ∧ x ∈ D
  · obtain ⟨b,u,v⟩ := ex
    have aux (U : Finset V) (sz : U.card = 2) (m : b ∈ U) :
        ∃ a, a ≠ b ∧ U = {a,b} := by
      obtain ⟨a,c,ne,rfl⟩ := card_eq_two.mp sz
      simp at m
      rcases m with rfl|rfl
      · exact ⟨c,ne.symm,pair_comm ..⟩
      · exact ⟨a,ne,rfl⟩
    obtain ⟨a,ab,rfl⟩ := aux C cc u
    obtain ⟨c,cb,rfl⟩ := aux D dd v
    have ac' : a ≠ c := by
      intro eq
      subst c
      exact ab (one a (by simp) (by simp) b u v)
    rw [pair_comm c b]
    exact three a b c ab ac' cb.symm
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp cc
    obtain ⟨c,d,cd,rfl⟩ := card_eq_two.mp dd
    have sep : ∀ x ∈ ({a,b} : Finset V), ∀ y ∈ ({c,d} : Finset V), x ≠ y :=
      fun x hx y hy eq => ex ⟨x,hx,eq.symm ▸ hy⟩
    apply four a b c d ab _ _ _ _ cd <;> apply sep <;> simp

variable {I H : Type} [Fintype I] [Fintype H] [DecidableEq H] {q : ℕ}
theorem small (s : System I H q)
    (nc : ∀ i a b, a ≠ b → ¬ central s i a b) : Fintype.card I ≤ 6 := by
  classical
  let V := H ⊕ Fin 4
  let f : H → V := Sum.inl
  have inj : Function.Injective f := fun _ _ h => Sum.inl.inj h
  let A := fun i => (supp (s.y i)).image f
  let B := fun i => (supp (s.x i)).image f
  have mem (x : H → ℕ) (h : H) : f h ∈ (supp x).image f ↔ 0 < x h := by
    simp [Finset.mem_image, inj.eq_iff,supp]
  have each (i : I) : Fintype.card (Perm V) ≤ (event (A i) (B i)).card * 6 := by
    refine mass6 _ _ (card_image_le.trans (s.sy i)) (card_image_le.trans (s.sx i))
      (by simp [V]) ?_
    intro a ha ka b hb kb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_contra e
    exact nc i x y (fun eq => e (congrArg f eq))
      ⟨(mem ..).mp ka,(mem_filter.mp hx).2,(mem ..).mp kb,(mem_filter.mp hy).2⟩
  have dj : (↑(univ : Finset I) : Set I).PairwiseDisjoint (fun i => event (A i) (B i)) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p u v
    obtain ⟨a,b,ab,h1,h2,h3,h4,_⟩ := cross s ne
    have h := (ev ..).mp u (f b) ((mem ..).mpr h4) (f a) ((mem ..).mpr h1) (inj.ne ab.symm)
    exact (not_lt_of_ge h.le) ((ev ..).mp v (f a) ((mem ..).mpr h2) (f b) ((mem ..).mpr h3) (inj.ne ab))
  have total := card_le_univ (univ.biUnion fun i => event (A i) (B i))
  rw [card_biUnion dj] at total
  have bound := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [← sum_mul,] at bound
  simp at bound
  exact Nat.le_of_mul_le_mul_right (bound.trans (by rw [mul_comm 6];exact Nat.mul_le_mul_right _ total)) Fintype.card_pos
end Two
