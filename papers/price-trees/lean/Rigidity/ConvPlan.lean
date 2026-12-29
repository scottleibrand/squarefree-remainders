import Rigidity.ConvProgram
import Rigidity.TernaryPressure

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k : ℕ} {L : SplitRows k} {w : Fin k → ℝ} {b u : ℝ}

/-- Lowering the endpoint creates enough room for a choice of
simultaneously optimal strictly positive prices and edge transfers.
The physical split times have not changed. -/
theorem pricePlan_of_program (hk : 2 ≤ k) (h : splitProgram L w b) (hu : u < b) :
    ∃ z : Fin k → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, z i = 1-u) ∧
      splitTime z u = splitTime w b ∧ pricePlan L z u := by
  let l : Fin k := ⟨k-1,by omega⟩
  let z := fun i => w i + if l = i then b-u else 0
  have wt (i : Fin k) : 0 ≤ z i := by
    apply add_nonneg (h.2.2.1 i)
    split
    · exact sub_nonneg.mpr hu.le
    · exact le_rfl
  have sumz (g : Fin k → ℝ) :
      ∑ i, z i * g i = ∑ i, w i * g i + (b-u)*g l := by
    simp [z,add_mul,sum_add_distrib,ite_mul]
  have time : splitTime z u = splitTime w b := by
    ext v
    have e := sumz (fun i : Fin k => if v.val < i.val then 1 else 0)
    have hv : v.val < l.val := v.isLt
    simp only [mul_ite,mul_one,mul_zero,hv,ite_true] at e
    unfold splitTime
    rw [e]
    ring
  refine ⟨z,wt,?_,time,?_⟩
  · have e := sumz fun _ => 1
    simp only [mul_one,h.2.2.2.1] at e
    linarith
  · have hpos : 0 < ((k-1:ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
    refine pricePlan_of_margin (cone_positive L hk) wt
      (mul_pos (sub_pos.mpr hu) (one_div_pos.mpr hpos)) ?_
    intro p hp
    rw [time,sumz (fun i : Fin k => splitPressure L i.val p),add_comm]
    exact add_le_add (h.2.2.2.2 p hp)
      (mul_le_mul_of_nonneg_left (splitPressure_full L hk hp) (sub_nonneg.mpr hu.le))

end
end Rigidity
