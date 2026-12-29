import Rigidity.LowerOrderFork
namespace Rigidity
open Finset Filter
open scoped Classical Topology
noncomputable section
variable {k : ℕ} {L : SplitRows k} {p : Prices k} {A B : SplitSet k}
  {π : Equiv.Perm (Slot k)} {q : BitColumn k → ℝ} {v w : Slot k}

variable {i : Fin k} {x y : BitColumn k}

namespace LowerFork

open Real in
theorem log_code (L : SplitRows k) (v : Slot k) (x : BitColumn k) (z : ℝ) :
    0 < forkWeight L v z x (pressCode L v x) ∧
    log (forkWeight L v z x (pressCode L v x)) =
      (if (pressFree L v false x ∧ pressFree L v true x) ∧ splitLetter L v x = 0 then z else 0) -
      (log 2 * (freeCount (pressFree L v false x) + freeCount (pressFree L v true x)) -
      (if pressFree L v false x ∧ pressFree L v true x then pressD z else 0)) := by
  by_cases hf : pressFree L v false x <;> by_cases hg : pressFree L v true x
  · by_cases h0 : splitLetter L v x = 0
    · simp [forkWeight,pressCode,hf,hg,freeCount,pressD,h0,
        log_div (exp_pos z).ne' (show 2+exp z ≠ 0 by positivity)]
      exact ⟨by positivity,by ring⟩
    by_cases h1 : splitLetter L v x = 1 <;>
      simp [forkWeight,pressCode,hf,hg,freeCount,pressD,h0,h1,
        show (2:Fin 3) ≠ 0 by decide]
    all_goals exact ⟨by positivity,by ring⟩
  all_goals
    cases h₁ : x (L.left v) <;> cases h₂ : x (L.right v) <;>
      simp [forkWeight,pressCode,hf,hg,freeCount,h₁,h₂,show (1:Fin 3) ≠ 2 by decide,
        show (0:Fin 3) ≠ 2 by decide]

def make (h : LowerFork L i A B v) (z : BitColumn k → ℝ)
    (hz : ∀ x y, pressLetters L (B.erase v) x y → z x = z y) :
    LowerOrderKernel (pressLetters L (B.erase v)) (pressLetters L B)
      (fun x => if exchMerge L B v x then z x else 0) (exchBranchPay L B v z) where
  c x := pressCode L v (retainedBits L A x)
  w x := forkWeight L v (z x) (retainedBits L A x)
  F b := forkLift L v (retainedBits L A b.1,b.2)
  base := pressLetters_equiv ..
  fine := pressLetters_equiv ..
  joint := h.joint
  pos := fun _ _ => forkWeight_nonneg ..
  total := fun _ => forkWeight_total ..
  strict := fun _ => (log_code ..).1
  fixed := by
    intro x y he
    funext j
    simp only [forkWeight,hz x y he,pressFree_congr v (h.desc he)]
  pay := by
    intro x
    have he := (log_code L v (retainedBits L A x) (z x)).2
    simp only [exchMerge,exchBoth,exchBranchPay,h.free,retainedBits_eq h.canon h.legal,
      h.subset h.active,↓reduceIte] at he ⊢
    rw [he]
    congr! <;> exact congrArg _ (Subsingleton.elim _ _)
  value := by
    intro x y he
    have hf (d) : childFree L B v d x ↔ childFree L B v d y := by
      rw [← h.free,← h.free]
      exact pressFree_congr v (h.desc he) d
    simp only [exchBranchPay,exchBoth,hf,hz x y he]
    congr!
    exact congrArg _ (Subsingleton.elim _ _)
  keep := fun b => h.keep _ _
  code := fun b hw => h.code hw

end LowerFork

end
end Rigidity
