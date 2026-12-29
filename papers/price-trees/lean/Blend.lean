import Defect

/-! Exact linearity for arbitrary changes q in the ordered price
recursion, including comparison prices supported on one branch. -/
namespace Ties
open Finset Real
noncomputable section

structure Blend (p q : Word → ℝ) (S : Finset Word) (a : Cell) (f : Word → Cell) : Prop where
  fst : ∀ i ∈ S, (f i).1 = a.1
  total : ∑ i ∈ S, q i/p i * (f i).2 = a.2

variable {S : Finset Word} {a b : Cell} {f g : Word → Cell} {p q : Word → ℝ} {w : Word}

namespace Blend

lemma zero (p q S) : Blend p q S 0 (fun _ => 0) :=
  ⟨fun _ _ => rfl, by simp⟩

lemma add (e : Blend p q S a f) (h : Blend p q S b g) :
    Blend p q S (a+b) (fun i => f i + g i) :=
  ⟨fun x hx => by rw [Prod.fst_add,Prod.fst_add,e.fst x hx,h.fst x hx],
    by simp only [Prod.snd_add,mul_add,sum_add_distrib,e.total,h.total]⟩

lemma sub (e : Blend p q S a f) (h : Blend p q S b g) :
    Blend p q S (a-b) (fun i => f i - g i) :=
  ⟨fun x hx => by rw [Prod.fst_sub,Prod.fst_sub,e.fst x hx,h.fst x hx],
    by simp only [Prod.snd_sub,mul_sub,sum_sub_distrib,e.total,h.total]⟩

lemma sum {X : Type} (T : Finset X) {A : X → Cell} {F : Word → X → Cell}
    (e : ∀ y ∈ T, Blend p q S (A y) (fun x => F x y)) :
    Blend p q S (∑ y ∈ T, A y) (fun x => ∑ y ∈ T, F x y) := by
  constructor
  · intro i hi
    rw [Prod.fst_sum,Prod.fst_sum]
    exact sum_congr rfl fun j hj => (e j hj).fst i hi
  · simp only [Prod.snd_sum,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j hj => (e j hj).total

lemma price (H : Growth p) (q : Word → ℝ) (e : w ∈ S) :
    ∑ i ∈ S, q i/p i * bump p i w = q w := by
  simp [bump,e,(H.pos _).ne']

lemma scale (H : Growth p) (q : Word → ℝ) (e : w ∈ S) (c : ℝ) :
    ∑ i ∈ S, q i/p i * (c * bump p i w) = c*q w := by
  rw [← price H q e,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma at_bonus (H : Growth p) (q : Word → ℝ) (h : Ancestral S) (e : w ∈ S) :
    Blend p q S (leaf p q w) (fun i => leaf p (bump p i) w) := by
  refine ⟨fun _ _ => rfl,?_⟩
  change ∑ i ∈ S, q i/p i * bonus (bump p i) w = bonus q w
  have ew := (h w e).2 w.dropLast List.nil_prefix (List.dropLast_prefix w)
  by_cases ne : w = []
  · simp [bonus,ne]
  simp only [bonus,ne,ite_false,scale H q ew]

lemma sons (H : Growth p) (q : Word → ℝ) (e : w ∈ S) :
    Blend p q S (children p q w) (fun i => children p (bump p i) w) :=
  ⟨fun _ _ => rfl,scale H q e _⟩

lemma free (H : Growth p) (q : Word → ℝ) (h : Ancestral S) (e : w ∈ S) :
    Blend p q S (freeTerm p q w) (fun i => freeTerm p (bump p i) w) :=
  ((sons H q e).sub (at_bonus H q h e)).sub (b:=(p w,q w)) (g:=fun i => (p w,bump p i w))
    ⟨fun _ _ => rfl,price H q e⟩

lemma soft (H : Growth p) (e : w ∈ S) (F : Blend p q S a f) :
    Blend p q S (pushSoft (p w) (q w) a) (fun i => pushSoft (p w) (bump p i w) (f i)) := by
  constructor
  · intro i hi
    simp only [pushSoft,F.fst i hi]
  · have eq : (∑ i ∈ S, q i/p i * (pushSoft (p w) (bump p i w) (f i)).2) =
        ∑ i ∈ S, (q i/p i*(entropy (a.1/p w)*bump p i w) +
          gate (a.1/p w)*(q i/p i*(f i).2)) := by
      apply sum_congr rfl
      intro i hi
      simp only [pushSoft,response,F.fst i hi]
      ring
    rw [eq,sum_add_distrib,scale H q e,←mul_sum,F.total]
    rfl

end Blend

#print axioms Blend.soft
end
end Ties
