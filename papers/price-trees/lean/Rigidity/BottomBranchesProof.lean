import Rigidity.BottomBranches

/-! Identification of the law at a sorted optimum from the event
comparisons. No positivity of all letter masses is assumed. -/
namespace Rigidity
open Finset Real
open scoped Classical
noncomputable section

variable {k : ℕ} {L : SplitRows k} {A : SplitSet k}
  {q : BitColumn k → ℝ} {τ : Equiv.Perm (Slot k)} {v : Slot k} {x : BitColumn k}

private theorem atom_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] {p : Ω → ℝ} {R : Ω → Ω → Prop}
    (hp : ∀ x, 0 ≤ p x) (hR : Equivalence R) (o : Ω → ι) {x : Ω} (hx : 0 < p x) :
    ∑ a, reverseAtom p R o x a = 1 := by
  have hm : 0 < blockMass p R x := by
    apply sum_pos'
    · exact fun y _ => by split <;> simp [hp y]
    exact ⟨x,mem_univ _,by simp [hR.refl x,hx]⟩
  simp only [reverseAtom,div_eq_mul_inv,←sum_mul]
  rw [sum_comm]
  suffices h : (∑ y, ∑ a : ι, if R x y ∧ o y = a then p y else 0) = blockMass p R x by
    rw [h,mul_inv_cancel₀ hm.ne']
  unfold blockMass
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single_of_mem (o y) (mem_univ _)]
  · simp
  intro j _ hj
  simp [hj.symm]

private theorem atom_support {a : Fin 3} (h : retainedAtoms L τ q A v x a ≠ 0) :
    ∃ y, keptHistory L τ A v x y ∧ letterCode L v y = a := by
  by_contra h'
  apply h
  unfold retainedAtoms reverseAtom
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro y _
  exact ite_eq_right (fun hy => h' ⟨y,hy⟩)

private theorem branch_forced {r : Fin 3 → ℝ} (hs : ∑ a, r a = 1)
    {c : Fin 3} (hc : ∀ a, r a ≠ 0 → a = c) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ a, r a = stepProb .forced (σ a) := by
  have he (a) (h : a ≠ c) : r a = 0 := by_contradiction fun h' => h (hc _ h')
  rw [sum_eq_single_of_mem c (mem_univ _) (fun a _ ha => he a ha)] at hs
  refine ⟨Equiv.swap c 0,fun a => ?_⟩
  by_cases ha : a = c
  · simp [ha,hs,stepProb]
  have h : Equiv.swap c 0 a ≠ 0 := by
    simpa using (Equiv.swap c 0).injective.ne ha
  simp [he a ha,stepProb,h]

private theorem branch_fair {r : Fin 3 → ℝ} (hs : ∑ a, r a = 1)
    (hc : r 0 ≤ r 1 + r 2 ∧ r 1 ≤ r 0 ∧ r 2 ≤ r 0)
    (he : r 1 = 0 ∨ r 2 = 0) :
    r 0 = 1/2 ∧ ∃ σ : Equiv.Perm (Fin 3), ∀ a, r a = stepProb .fair (σ a) := by
  rw [Fin.sum_univ_three] at hs
  rcases he with h|h
  · refine ⟨by linarith,Equiv.swap 1 2,fun a => ?_⟩
    fin_cases a <;> norm_num [stepProb,Equiv.swap_apply_def] <;> linarith
  refine ⟨by linarith,1,fun a => ?_⟩
  fin_cases a <;> norm_num [stepProb] <;> linarith


private theorem nonzero_signs {x y : BitColumn k} (h : letterCode L v x = 1)
    (h' : letterCode L v y = 2) : x (L.left v) ≠ y (L.left v) ∧ x (L.right v) ≠ y (L.right v) := by
  unfold letterCode splitLetter liftBits at h h'
  cases hx : x (L.left v) <;> cases hy : y (L.left v) <;>
    cases hx' : x (L.right v) <;> cases hy' : y (L.right v) <;>
    simp [hx,hy,hx',hy'] at h h' ⊢
  all_goals norm_num at *

theorem optimalBranches_of_checks (e : branchChecks k) : optimalBranches k := by
  intro L hc p hp hp' i τ hτ q hq hm A ha v hv x hx
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e L hc p hp hp' i τ hτ q hq hm A ha v hv x hx
  let f := childFree L A v false x
  let g := childFree L A v true x
  let r := retainedAtoms L τ q A v x
  have hs : ∑ a, r a = 1 := atom_sum hq.1.1 keptHistory_equiv _ hx
  change branchLaw f g r
  unfold branchLaw
  by_cases h : f ∧ g
  · rw [ite_eq_left h]
    have ht : r 0 ≤ r 1 + r 2 ∧ r 1 ≤ r 0 ∧ r 2 ≤ r 0 := h₁ (.inl h.1)
    have he : r 1 = r 2 := h₂ h
    rw [Fin.sum_univ_three] at hs
    refine ⟨r 0,by linarith,by linarith,?_⟩
    funext a
    fin_cases a <;> norm_num [stepProb] <;> linarith
  rw [ite_eq_right h]
  by_cases hh : f ∨ g
  · have hn : r 1 = 0 ∨ r 2 = 0 := by
      by_contra! he
      obtain ⟨a,ha',ha''⟩ := atom_support he.1
      obtain ⟨b,hb',hb''⟩ := atom_support he.2
      obtain ⟨hleft,hright⟩ := nonzero_signs ha'' hb''
      exact h ⟨by_contradiction fun hf => hleft ((h₃ hf a ha').symm.trans (h₃ hf b hb')),
        by_contradiction fun hg => hright ((h₄ hg a ha').symm.trans (h₄ hg b hb'))⟩
    rw [ite_eq_left hh]
    obtain ⟨hz,he⟩ := branch_fair hs (h₁ hh) hn
    exact ⟨fun _ => hz,he⟩
  rw [ite_eq_right hh]
  refine ⟨fun h => (hh h).elim,branch_forced hs (c := letterCode L v x) ?_⟩
  intro a h'
  obtain ⟨y,hy,hc⟩ := atom_support h'
  rw [← hc]
  apply letterCode_iff.mpr
  simp only [splitLetter,liftBits,h₃ (fun h => hh (.inl h)) y hy,h₄ (fun h => hh (.inr h)) y hy]

end
end Rigidity
