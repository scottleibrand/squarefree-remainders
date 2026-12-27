import PackDivide

namespace Pack
open Finset Real Filter
open scoped Classical Topology
noncomputable section
open MvPolynomial
variable {k n m r : ℕ}

abbrev Poly (k : ℕ) := MvPolynomial (Fin k) ℚ

def transform (P : Poly (k+1)) : Poly (k+1) :=
  eval₂Hom MvPolynomial.C (shares (X : Fin (k+1) → Poly (k+1))) P

theorem evaluate (P : Poly (k+1)) (z : Fin (k+1) → ℚ) :
    eval z (transform P) = eval (shares z) P := by
  have a : (eval z).comp MvPolynomial.C = RingHom.id ℚ := by ext r;simp
  unfold transform
  rw [map_eval₂Hom,a]
  simp only [shares,map_carve,eval_X]
  rfl

theorem survives {P : Poly (k+1)} (nz : P ≠ 0) : transform P ≠ 0 := by
  let S := (range (P.totalDegree+1)).image fun i : ℕ => (i:ℚ)+1
  have big : P.totalDegree < S.card := by
    have inj : Set.InjOn (fun i : ℕ => (i:ℚ)+1) ↑(range (P.totalDegree+1)) := by
      intro i _ j _ eq
      exact Nat.cast_injective (add_right_cancel eq)
    unfold S
    rw [card_image_of_injOn inj,card_range]
    omega
  obtain ⟨y,m,g⟩ := Defect.escape nz big
  have pos (i) : 0 < y i := by
    obtain ⟨j,_,e⟩ := mem_image.mp (m i)
    rw [← e]
    positivity
  obtain ⟨z,q⟩ := onto y pos
  intro eq
  apply g
  rw [← q,← evaluate,eq,map_zero]

/-- No nonzero polynomial rules out every packed choice on a sufficiently
large grid. We allow the starting amount to vary over that same grid. -/
theorem escapes {P : Poly (k+1)} (nz : P ≠ 0)
    {S : Finset ℚ} (big : (transform P).totalDegree < S.card) :
    ∃ s ∈ S, ∃ x : Fin k → ℚ, (∀ i, x i ∈ S) ∧ eval (carve k s x) P ≠ 0 := by
  obtain ⟨z,u,g⟩ := Defect.escape (survives nz) big
  rw [evaluate] at g
  exact ⟨z 0,u _,fun i => z i.succ,fun _ => u _,g⟩

#print axioms escapes
end
end Pack
