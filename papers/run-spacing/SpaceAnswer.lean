import SpaceKernel
import SpacePermanent
import SpaceSmooth

namespace RunSpacing
open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Assignment (I : Type) := {f : I → I // Function.Surjective f}

lemma permanent_as_sum (A : I → I → ℂ) :
    permanent A = ∑ f : Assignment I, ∏ i, A i (f.val i) := by
  unfold permanent
  rw [← sum_filter]
  exact sum_subtype (p := fun f : I → I => Function.Surjective f)
    (univ.filter fun f : I → I => Function.Surjective f) (fun _ => by simp) (fun f : I → I => ∏ i, A i (f i))

/-- Spacing for assignments of distinct labels. For each pair of frequencies
the phase must factor by rows. Good rows and bounds may vary with the pair. -/
theorem assignment_spacing {D H : ℕ} (S : Finset (Fin D)) (P : Finset (Assignment I))
    (x : Assignment I → ℂ) (u : ℂ) (C : ℝ) (hp : 0 < H) (hc : 0 ≤ C)
    (hx : ∀ a, ‖x a‖ = 1) (hu : ‖u‖ = 1) (hd : u ^ D = 1)
    (hi : Function.Injective (fun j : Fin H => u ^ (j : ℕ)))
    (he : H * C ≤ (Fintype.card (Assignment I) : ℝ) / 2)
    (hf : ∀ i j : Fin H, i ≠ j →
      ∃ (A : I → I → ℂ) (b : ℂ) (G : Finset I) (B R : ℝ),
      (∀ f : Assignment I, x f ^ (i : ℕ) * conj (x f ^ (j : ℕ)) =
        b * ∏ t, A t (f.val t)) ∧
      ‖b‖ = 1 ∧ (∀ t l, ‖A t l‖ ≤ 1) ∧ 0 < G.card ∧ 0 ≤ B ∧ 0 ≤ R ∧
      (∀ t ∈ G, ∀ k ∈ G, ‖∑ l, A t l * conj (A k l)‖ ≤
        (if t = k then (Fintype.card I : ℝ) else 0) + B) ∧
      (Fintype.card I : ℝ) * (Fintype.card I + (G.card : ℝ) * B) ≤ R^2 * G.card ∧
      (2 : ℝ)^Fintype.card I * (R^G.card * (Fintype.card I : ℝ)^Gᶜ.card) ≤ C)
    (ha : ∀ a, a ∉ P → ∀ z ∈ S, 16 ≤ (H : ℝ) * ‖x a * u ^ (z : ℕ) - 1‖^2) :
    S.card * (Fintype.card (Assignment I) : ℝ) ≤ 4 * D * P.card := by
  refine spacing S P x u C hp hc hx hu hd hi he ?_ ha
  intro i j hij
  obtain ⟨A,b,G,B,R,hph,hb,hu',hg,hB,hR,hg',hr,hc'⟩ := hf i j hij
  simp_rw [hph]
  rw [← mul_sum, ← permanent_as_sum, norm_mul, hb, one_mul]
  exact (permanent_bound G A hg hB hR hu' hg' hr).trans hc'

#print axioms assignment_spacing

end
end RunSpacing
