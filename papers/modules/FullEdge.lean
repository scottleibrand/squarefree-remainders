import FullLines
import SlopeTogether
import ScreenConclusion

/-! Marking remainders with no large square divisor controls every event
on the record of prime-square hits by coupling to the same choice. -/
namespace FullScreen
open Finset Filter Real ShiftGap ShiftGap.Rankin PowerStatement JointStatement
open Slope FullStatement ScreenStatement ExceptionQuestion BinaryLayer Spread
open scoped Classical
noncomputable section
variable {a δ η : ℝ} {n h k K B : ℕ}

lemma split_count (B h k n : ℕ) :
    size (Screen.large B h k n) + size (marked (free B) h k n) = size (viable h k n) := by
  have e : marked (free B) h k n = (viable h k n).filter (fun t => ¬hitAbove B (n-value t)) := by
    ext t
    rw [marked,mem_filter,mem_filter]
    rfl
  unfold size
  rw [e,← Nat.cast_add]
  exact congrArg Nat.cast (card_filter_add_card_filter_not (s:=viable h k n)
    (fun s => hitAbove B (n-value s)))

lemma edge (odd : Odd n) (ht : H n = h) (p : 1 ≤ k) (fit : k+2 ≤ h)
    (wide : 4*K ≤ h) (dk : (K:ℝ) ≤ δ*h) (ap : 0 < a) (al : a ≤ 1) (dp : 0 < δ)
    (ok : prepared (free B) a δ h K n) (atEdge : k ≤ K ∨ h-k ≤ K)
    (scale : 1 - η ≤ a - 8*δ*(K+1)) :
    0 < D k n ∧ sampleRate (hitAbove B) k n ≤ η := by
  have den : 0 < D k n := (Nat.choose_pos (by omega : k ≤ h-1)).trans_le
    (DyadicEdge.denom (h:=h-1) odd (by omega) k)
  refine ⟨den,?_⟩
  rw [Screen.above_eq,Screen.above_odd odd,div_le_iff₀ (by exact_mod_cast den : 0 < (D k n:ℝ)),
    Buffer.possible odd,ht]
  have m := edge_count odd ht p fit wide dk ap al dp ok atEdge
  change size (Screen.large B h k n) ≤ η * size (viable h k n)
  linarith only [m,split_count B h k n,mul_le_mul_of_nonneg_right scale (size_nonneg (viable h k n))]

#print axioms split_count
#print axioms edge
end
end FullScreen
