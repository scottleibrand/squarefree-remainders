import Accuracy

/-! At any vertex we may replace one child branch by a fresh finite
tree that covers its incoming edge. We need the tests only at the
original root, before and after replacement. -/
namespace Ties
open Finset Real
noncomputable section
variable {p q : Word → ℝ} {a b w : Word} {S : Finset Word} {n : ℕ}

def socket (a : Word) := a++[false]

def splice (p q : Word → ℝ) (a w : Word) :=
  if socket a <+: w then 5 * p a * q (door++w.drop (socket a).length) else p w

lemma splice_inside (p q a w) :
    splice p q a (socket a++w) = 5 * p a * q (door++w) := by
  rw [splice,ite_eq_left (List.prefix_append _ _),List.drop_left]

lemma splice_outside (p q : Word → ℝ) (h : ¬socket a <+: w) :
    p w = splice p q a w ∧ bonus p w = bonus (splice p q a) w := by
  have u : ¬socket a <+: w.dropLast := fun e => h (e.trans (List.dropLast_prefix _))
  simp [splice,bonus,h,u]

lemma socket_long (a : Word) : ¬socket a <+: a := by
  intro e
  have := e.length_le
  simp [socket] at this

lemma splice_growth (H : Growth p) (A : Ready q n) (a : Word) :
    Growth (splice p q a) := by
  have ht : 0 < 5*p a := mul_pos (by norm_num) (H.pos _)
  have both (i : Word) (c) :
      splice p q a i ≤ 2/5 * splice p q a (i++[c]) ∧
      splice p q a (i++[c]) ≤ 5 * splice p q a i := by
    by_cases e : socket a <+: i
    · obtain ⟨j,rfl⟩ := e
      rw [List.append_assoc,splice_inside,splice_inside,←List.append_assoc]
      constructor
      · rw [mul_left_comm (2/5:ℝ)]
        exact mul_le_mul_of_nonneg_left (A.G.lower _ _) ht.le
      rw [mul_left_comm (5:ℝ) (5*p a)]
      exact mul_le_mul_of_nonneg_left (A.G.upper _ _) ht.le
    rw [←(splice_outside p q e).1]
    by_cases z : socket a <+: i++[c]
    · have eq : socket a = i++[c] := Classical.byContradiction fun ne => e (previous z ne)
      obtain ⟨rfl,rfl⟩ : a=i ∧ false=c := by simpa [socket] using eq
      have v := splice_inside p q a []
      simp only [List.append_nil,A.one,mul_one] at v
      unfold socket at v
      rw [v]
      exact ⟨by linarith [H.pos a],le_rfl⟩
    rw [←(splice_outside p q z).1]
    exact ⟨H.lower _ _,H.upper _ _⟩
  refine ⟨?_,fun i c => (both i c).1,fun i c => (both i c).2⟩
  intro i
  unfold splice
  split
  · exact mul_pos ht (A.G.pos _)
  exact H.pos _

lemma splice_paid (H : Growth p) (A : Ready q n) (a) :
    CoversEntry (splice p q a) (socket a) (hang (socket a) (nodes n)) := by
  apply Replica.paid A.G (splice_growth H A a) (t:=5*p a) _
    (mul_pos (by norm_num) (H.pos _)) _ A.paid
  · exact fun i _ => splice_inside _ _ _ _
  rw [A.entry,socket,bonus_child,←(splice_outside p q (socket_long a)).1]
  ring

theorem splice_top (H : Growth p) (A : Ready q n)
    (B : TopTests p ((socket a).length+n)) : TopTests (splice p q a) ((socket a).length+n) := by
  have outer (R : Finset Word) (e : ∀ i ∈ R, ¬socket a <+: i) :
      cost p R = cost (splice p q a) R :=
    cost_congr_price H (fun i m => splice_outside p q (e i m))
  intro S m t v
  by_cases h : socket a ∈ S
  · have i : earlier [] (socket a) := ⟨List.nil_prefix,by simp [socket]⟩
    obtain ⟨_,_,u,r,k,x,y⟩ := t.remove_cut i h
    have f := B _ (sdiff_subset.trans m) r x
    rw [outer _ (fun j e g => (mem_sdiff.mp e).2 (mem_cut.mpr ⟨(mem_sdiff.mp e).1,g⟩))] at f
    have paid := splice_paid H A a (cut (socket a) S) (by
      rw [←hang_nodes]
      exact fun _ z => mem_cut.mpr ⟨m (mem_cut.mp z).1,(mem_cut.mp z).2⟩) k
    exact ((f.trans (le_add_of_nonneg_right paid)).trans
      (combine_cost (splice_growth H A _) y)).trans_eq (congrArg (cost _) u.symm)
  rw [←outer S (fun j e g => h ((t j e).2 _ List.nil_prefix g))]
  exact B S m t v

#print axioms splice_growth
#print axioms splice_paid
#print axioms splice_top
end
end Ties
