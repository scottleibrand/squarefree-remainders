import BoxLaw
import Mathlib.Tactic.FieldSimp

namespace Protected.Law
open Finset
open scoped Classical
noncomputable section
variable {X : Type} (L : Law X) (P : X → Prop)

def liftRate (a : ℝ) := if 1/2 ≤ a then a⁻¹ else 0

lemma liftRate_range (a : ℝ) : 0 ≤ liftRate a ∧ liftRate a ≤ 2 := by
  unfold liftRate
  split
  next h =>
    have g : 0 < a := by linarith
    rw [←one_div,div_le_iff₀ g]
    exact ⟨by positivity,by linarith⟩
  norm_num

def boost : Law X :=
  L.reweight (fun x => liftRate (L.prob P) * flag (P x))
    (fun _ => mul_nonneg (liftRate_range _).1 (flag_nonneg _))

lemma boost_one : (L.boost P).E (fun _ => 1) = liftRate (L.prob P) * L.prob P := by
  simp only [boost,reweight,mul_one,L.scale,prob]

lemma boost_le : (L.boost P).E (fun _ => 1) ≤ 1 := by
  rw [boost_one,liftRate]
  split
  next h =>
    rw [inv_mul_cancel₀ (by linarith : L.prob P ≠ 0)]
  simp

lemma boost_ok : (L.boost P).prob P = (L.boost P).E (fun _ => 1) := by
  rw [boost_one]
  change L.E (fun x => liftRate (L.prob P) * flag (P x) * flag (P x)) = _
  simp only [mul_assoc,flag_mul,and_self,L.scale,prob]

lemma boost_save {a : ℝ} (hit : 1 - a ≤ L.prob P) :
    1 - 4*a^2 ≤ (L.boost P).prob P := by
  rw [boost_ok,boost_one,liftRate]
  split
  next h =>
    rw [inv_mul_cancel₀ (by linarith : L.prob P ≠ 0)]
    nlinarith
  next h =>
    have : 1/2 < a := by linarith
    nlinarith

lemma boost_upper (Q : X → Prop) : (L.boost P).prob Q ≤ 2 * L.prob Q := by
  change L.E (fun x => liftRate (L.prob P) * flag (P x) * flag (Q x)) ≤ 2 * L.E (fun x => flag (Q x))
  rw [← L.scale]
  apply L.mono
  intro x
  apply mul_le_mul_of_nonneg_right _ (flag_nonneg _)
  exact (mul_le_of_le_one_right (liftRate_range _).1 (flag_le _)).trans (liftRate_range _).2

lemma boost_max (Q : X → Prop) : (L.boost P).prob Q ≤ 1 :=
  ((L.boost P).mono fun _ => flag_le _).trans (L.boost_le P)

/-- Removing a union only costs the sum of the individual charges. -/
lemma avoid {I : Type} (F : Finset I) (J : I → X → Prop) (G : X → Prop) (E : I → ℝ)
    (g : L.prob G = 1) (u : ∀ i ∈ F, L.prob (J i) ≤ E i)
    (keep : ∀ x, G x → (∀ i ∈ F, ¬J i x) → P x) :
    1 - ∑ i ∈ F, E i ≤ L.prob P := by
  rw [←g]
  refine (sub_le_sub_left (sum_le_sum u) _).trans ?_
  unfold prob
  rw [←L.sum F (fun i x => flag (J i x)),←L.sub]
  apply L.mono
  intro x
  have nn : 0 ≤ ∑ i ∈ F, flag (J i x) := sum_nonneg fun _ _ => flag_nonneg _
  by_cases gx : G x
  · rw [flag_yes gx]
    by_cases hh : ∀ i ∈ F, ¬J i x
    · rw [flag_yes (keep x gx hh)]
      linarith
    push Not at hh
    obtain ⟨i,hi,h⟩ := hh
    have one := single_le_sum (s := F) (f := fun j => flag (J j x)) (fun _ _ => flag_nonneg _) hi
    rw [flag_yes h] at one
    linarith [flag_nonneg (P x)]
  rw [flag_no gx]
  linarith [flag_nonneg (P x)]

#print axioms boost_save
#print axioms avoid
end
end Protected.Law
