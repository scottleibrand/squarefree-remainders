import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive linear expectations. Only iterated finite averages are needed. -/
namespace Protected
open Finset
open scoped Classical
noncomputable section

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma flag_yes {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] lemma flag_no {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

lemma flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
lemma flag_mono {P Q : Prop} (h : P → Q) : flag P ≤ flag Q := by
  by_cases hP : P
  · rw [flag_yes hP,flag_yes (h hP)]
  rw [flag_no hP]
  exact flag_nonneg _

lemma flag_mul (P Q : Prop) : flag P * flag Q = flag (P ∧ Q) := by
  by_cases h : P <;> simp [h,flag]

structure Law (X : Type) where
  E : (X → ℝ) → ℝ
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  scale : ∀ (r : ℝ) f, E (fun x => r * f x) = r * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g

namespace Law
variable {X Y : Type} (L : Law X)

def prob (f : X → Prop) := L.E fun x => flag (f x)

@[simp] lemma zero : L.E (fun _ => 0) = 0 := by simpa using L.scale 0 (fun _ => 0)

lemma nn {f} (h : ∀ x, 0 ≤ f x) : 0 ≤ L.E f :=
  L.zero.symm.le.trans (L.mono h)

lemma prob_nn (P) : 0 ≤ L.prob P := L.nn (fun _ => flag_nonneg _)
lemma prob_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : L.prob P ≤ L.prob Q :=
  L.mono fun x => flag_mono (h x)

lemma witness {P : X → Prop} (h : 0 < L.prob P) : ∃ x, P x := by
  by_contra! hn
  simp [prob,hn,flag] at h

lemma sub (f g) : L.E (fun x => f x - g x) = L.E f - L.E g := by
  simp_rw [sub_eq_add_neg,L.add]
  rw [show (fun x => - g x) = (fun x => -1 * g x) by ext; simp,L.scale,neg_one_mul]

lemma sum {I : Type} (F : Finset I) (g : I → X → ℝ) :
    L.E (fun x => ∑ i ∈ F, g i x) = ∑ i ∈ F, L.E (g i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F no ih => simp only [sum_insert no,L.add,ih]

def point (x : X) : Law X := ⟨fun f => f x, fun _ _ => rfl,fun _ _ => rfl,fun h => h x⟩

def bind (K : X → Law Y) : Law Y where
  E f := L.E fun x => (K x).E f
  add f g := by simp only [Law.add]
  scale r f := by simp only [Law.scale]
  mono h := L.mono fun x => (K x).mono h

def map (u : X → Y) : Law Y where
  E f := L.E fun x => f (u x)
  add _ _ := L.add _ _
  scale _ _ := L.scale _ _
  mono h := L.mono fun x => h (u x)

def reweight (g : X → ℝ) (ng : ∀ x, 0 ≤ g x) : Law X where
  E f := L.E fun x => g x * f x
  add f h := by simp only [mul_add,L.add]
  scale r f := by simp only [mul_left_comm (g _) r,L.scale]
  mono h := L.mono fun x => mul_le_mul_of_nonneg_left (h x) (ng x)

def uniform (S : Finset X) : Law X where
  E f := (S.card:ℝ)⁻¹ * ∑ x ∈ S, f x
  add _ _ := by simp only [sum_add_distrib,mul_add]
  scale _ _ := by rw [←mul_sum,mul_left_comm]
  mono h := mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) (by positivity)

lemma uniform_one {S : Finset X} (h : S.Nonempty) :
    (uniform S).E (fun _ => 1) = 1 := by
  have p := card_pos.mpr h
  simp [uniform, p.ne']

#print axioms bind
end Law
end
end Protected
