import Delete

/-! Euler identity for the actual ordered derivative. A simultaneous
unit percentage increase can also be computed by summing all single
percentage increases. -/
namespace Ties
open Finset Real
noncomputable section

structure Accounts (S : Finset Word) (a : Cell) (f : Word → Cell) : Prop where
  fst : ∀ x ∈ S, (f x).1 = a.1
  total : ∑ x ∈ S, (f x).2 = a.1

variable {S : Finset Word} {a b : Cell} {f g : Word → Cell} {p : Word → ℝ} {w : Word}

namespace Accounts

lemma zero (S) : Accounts S 0 (fun _ => 0) :=
  ⟨fun _ _ => rfl,by simp⟩

lemma add (e : Accounts S a f) (h : Accounts S b g) :
    Accounts S (a+b) (fun i => f i + g i) := by
  exact ⟨fun x hx => by rw [Prod.fst_add,Prod.fst_add,e.fst x hx,h.fst x hx],
    by simp only [Prod.snd_add,sum_add_distrib,Prod.fst_add,e.total,h.total]⟩

lemma sub (e : Accounts S a f) (h : Accounts S b g) :
    Accounts S (a-b) (fun i => f i - g i) := by
  exact ⟨fun x hx => by rw [Prod.fst_sub,Prod.fst_sub,e.fst x hx,h.fst x hx],
    by simp only [Prod.snd_sub,sum_sub_distrib,Prod.fst_sub,e.total,h.total]⟩

lemma sum {X : Type} (T : Finset X) {A : X → Cell} {F : Word → X → Cell}
    (e : ∀ y ∈ T, Accounts S (A y) (fun x => F x y)) :
    Accounts S (∑ y ∈ T, A y) (fun x => ∑ y ∈ T, F x y) := by
  constructor
  · intro i hi
    rw [Prod.fst_sum,Prod.fst_sum]
    exact sum_congr rfl fun j hj => (e j hj).fst i hi
  · simp only [Prod.snd_sum,Prod.fst_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => (e j hj).total

lemma at_price (p : Word → ℝ) (e : w ∈ S) :
    ∑ i ∈ S, bump p i w = p w := by
  simp [bump,e]

lemma at_bonus (p : Word → ℝ) (h : Ancestral S) (e : w ∈ S) :
    Accounts S (leaf p 0 w) (fun i => leaf p (bump p i) w) := by
  refine ⟨fun _ _ => rfl,?_⟩
  change ∑ i ∈ S, bonus (bump p i) w = bonus p w
  have ew := (h w e).2 w.dropLast List.nil_prefix (List.dropLast_prefix w)
  by_cases ne : w = []
  · simp [bonus,ne]
  simp only [bonus,ne,ite_false,←mul_sum,at_price p ew]

lemma sons (p : Word → ℝ) (e : w ∈ S) :
    Accounts S (children p 0 w) (fun i => children p (bump p i) w) :=
  ⟨fun _ _ => rfl,by simp only [children,←mul_sum,at_price p e]⟩

lemma free (p : Word → ℝ) (h : Ancestral S) (e : w ∈ S) :
    Accounts S (freeTerm p 0 w) (fun i => freeTerm p (bump p i) w) :=
  ((sons p e).sub (at_bonus p h e)).sub (b:=(p w,0)) (g:=fun i => (p w,bump p i w))
    ⟨fun _ _ => rfl,at_price p e⟩

lemma soft (H : Growth p) (e : w ∈ S) (F : Accounts S a f) :
    Accounts S (pushSoft (p w) 0 a) (fun i => pushSoft (p w) (bump p i w) (f i)) := by
  constructor
  · intro i hi
    simp only [pushSoft,F.fst i hi]
  · have eq : (∑ i ∈ S, (pushSoft (p w) (bump p i w) (f i)).2) =
        ∑ i ∈ S, (entropy (a.1/p w)*bump p i w + gate (a.1/p w)*(f i).2) := by
      apply sum_congr rfl
      intro i hi
      simp only [pushSoft,response,F.fst i hi]
    rw [eq,sum_add_distrib,←mul_sum,←mul_sum,at_price p e,F.total]
    change _ = Ties.soft (p w) a.1
    unfold entropy Ties.soft lg
    have hp := H.pos w
    field_simp
    ring

end Accounts

#print axioms Accounts.soft
end
end Ties
