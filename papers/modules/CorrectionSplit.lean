import CorrectionStatement
import PrimeLawConclusion

namespace Correction
open Finset Filter PrimeLawStatement PrimeLaw ScreenStatement CorrectionStatement
open scoped Classical Topology
noncomputable section
variable {B C p : ℕ}

lemma lower (E : Event) (x : ZMod (period B)) : test B (low B E) x = test B E x := by
  have eq : (fun p => p ≤ B ∧ probe B x p) = probe B x := by
    funext p
    exact propext ⟨And.right,fun h => ⟨(member.mp h.1).2.1,h⟩⟩
  exact congrArg E eq

lemma upper (F : Event) (x : ZMod (period B)) :
    test B (high B F) x = F (fun _ => False) := by
  have eq : (fun p => B < p ∧ probe B x p) = fun _ => False := by
    funext p
    exact propext (iff_false_intro fun h => h.1.not_ge (member.mp h.2.1).2.1)
  exact congrArg F eq

lemma initial (B : ℕ) (E F : Event) :
    model B (joint B E F) = model B E * model B (high B F) := by
  rw [PrimeLaw.const B (high B F) (F (fun _ => False)) (fun x => iff_of_eq (upper F x))]
  have eq (x : ZMod (period B)) :
      test B (joint B E F) x = (test B E x ∧ F (fun _ => False)) :=
    congrArg₂ And (lower E x) (upper F x)
  by_cases q : F (fun _ => False)
  · have h : test B (joint B E F) = test B E := by
      funext x
      rw [eq,and_iff_left q]
    simp only [model,h,ite_eq_left q,mul_one]
  rw [PrimeLaw.const B (joint B E F) False (fun x => by simp [eq,q]),ite_eq_right q]
  simp

lemma upperAdd (h : B < p) (F : Event) : addHit p (high B F) = high B (addHit p F) := by
  funext x
  apply congrArg F
  funext q
  apply propext
  change B < q ∧ (q = p ∨ x q) ↔ q = p ∨ B < q ∧ x q
  by_cases e : q=p
  · simp [e,h]
  simp [e]

lemma jointAdd (h : B < p) (E F : Event) :
    addHit p (joint B E F) = joint B E (addHit p F) := by
  funext x
  refine congrArg₂ And ?_ (congrFun (upperAdd h F) x)
  apply congrArg E
  funext q
  apply propext
  change q ≤ B ∧ (q = p ∨ x q) ↔ q ≤ B ∧ x q
  by_cases e : q=p
  · simp [e,h.not_ge]
  simp [e]

lemma together (h : B ≤ C) (E F : Event) :
    model C (joint B E F) = model B E * model C (high B F) := by
  induction C,h using Nat.le_induction generalizing F with
  | base => exact initial B E F
  | @succ C h ih =>
    by_cases g : 2 < C+1 ∧ (C+1).Prime
    · have t : B < C+1 := by omega
      rw [on g,on g,jointAdd t,upperAdd t,ih,ih]
      ring
    rw [off (skipped g),off (skipped g)]
    exact ih _

lemma factorize (B : ℕ) (E F : Event) :
    μ (joint B E F) = model B E * μ (high B F) := by
  apply tendsto_nhds_unique (convergence _)
  apply ((convergence (high B F)).const_mul (model B E)).congr'
  filter_upwards [eventually_ge_atTop B] with C h
  exact (together h E F).symm

theorem independent : splitLaw μ := by
  intro B E F
  refine ⟨?_,factorize B E F⟩
  let G : Event := fun _ => True
  have h : μ (high B G) = 1 := by
    apply tendsto_nhds_unique (convergence _) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun c => by
      change 1 = model c (high B G)
      rw [PrimeLaw.const c (high B G) True (fun _ => Iff.rfl)];simp
  have eq : joint B E G = low B E := by funext x;simp [joint,high,G]
  rw [← eq,factorize,h,mul_one]

#print axioms independent
end
end Correction
