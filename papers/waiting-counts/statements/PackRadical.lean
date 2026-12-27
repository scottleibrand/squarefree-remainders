import PackProject
import PackSource

namespace Pack
open Finset Real Filter NumberField IsDedekindDomain MvPolynomial
open scoped Classical Topology
noncomputable section
variable {k n m d p : ℕ} {s : ℚ} {S : Finset ℕ}

variable {y : Fin (k+1) → ℚ}

def contribution (a : Fin (k+2) → ℚ) (w : Place) :=
  if ∀ i j, w.valuation ℚ (a i) = w.valuation ℚ (a j)
  then (0:ℝ) else log w.asIdeal.absNorm / Module.finrank ℚ ℚ

lemma active (sp : 0 < s) (pr : ∀ p ∈ S, p.Prime)
    (good : ∀ i, supported S (y i / s)) {w : Place}
    (h : w ∈ Function.support (contribution (parts y s))) :
    w.asIdeal.absNorm ∈ S ∧ w.asIdeal = Ideal.span {(w.asIdeal.absNorm : 𝓞 ℚ)} := by
  have hit : ∃ p ∈ S, (p : 𝓞 ℚ) ∈ w.asIdeal := by
    by_contra! miss
    have eq (i j) := (level w miss sp good i).trans (level w miss sp good j).symm
    exact h (ite_eq_left eq)
  obtain ⟨p,hp,mem⟩ := hit
  rw [ideal_eq (pr _ hp) mem,norm_nat]
  exact ⟨hp,rfl⟩

theorem primes (sp : 0 < s) (pr : ∀ p ∈ S, p.Prime)
    (good : ∀ i, supported S (y i / s)) :
    Source.radical (parts y s) ≤ Defect.weight S := by
  let f := contribution (parts y s)
  let g := fun w : Place => w.asIdeal.absNorm
  have maps : Set.MapsTo g (Function.support f) ↑S :=
    fun _ hw => (active sp pr good hw).1
  have inj : Set.InjOn g (Function.support f) := by
    intro v hv w hw eq
    apply HeightOneSpectrum.ext
    exact (active sp pr good hv).2.trans ((congrArg
      (fun p : ℕ => Ideal.span {(p : 𝓞 ℚ)}) eq).trans (active sp pr good hw).2.symm)
  have fin := Set.Finite.of_injOn maps inj S.finite_toSet
  have formula : Source.radical (parts y s) = ∑ᶠ w, f w := by
    unfold Source.radical
    apply congrArg finsum
    funext w
    unfold f contribution
    split_ifs <;> rfl
  rw [formula]
  rw [finsum_eq_sum_of_support_subset_of_finite f (Set.Subset.refl _) fin]
  unfold Defect.weight
  apply sum_le_sum_of_injOn g
  · exact inj.mono (by simp)
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact maps (fin.mem_toFinset.mp hw)
  · intro w _
    unfold f contribution g
    split
    · exact log_natCast_nonneg _
    simp
  · exact fun _ _ _ => log_natCast_nonneg _

#print axioms primes
end
end Pack
