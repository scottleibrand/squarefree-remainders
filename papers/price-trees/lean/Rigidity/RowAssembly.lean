import Rigidity.RowClock
import Rigidity.RowLinear
import Rigidity.RowTree

namespace Rigidity
open Finset
open scoped Classical
noncomputable section
variable {k r : ℕ} {B : ℝ} {P : RowPaths k B}

theorem rowClock_bound (C : RowClock P r) (j : Fin (r+1)) : C.n j ≤ k-1 :=
  (C.increasing.monotone (Fin.le_last j)).trans_eq C.last

theorem rowClock_last (C : RowClock P r) : rowSpace P.L (C.n (Fin.last r)) = ⊤ := by
  rw [C.last]
  exact top_unique (fun x _ i hi => (i.isLt.not_ge hi).elim)

theorem rowClock_contains (C : RowClock P r) (j : Fin (r+1))
    {t : ℝ} (ht : t ≤ C.time j)
    (lo : (if h : j.val+1 ≤ r then C.time ⟨j.val+1,by omega⟩ else freezeRatio * B) < t) :
    ∀ i : Fin (k-1), i.val < C.n j ↔ max B t ≤ blockTime blockScale (P.v i) := by
  intro i
  rw [← C.active,max_le_iff, and_iff_right (P.times i),← C.atPath]
  refine ⟨fun h => ht.trans (C.desc.antitone h),fun h => ?_⟩
  by_contra! hn
  have hle : j.val+1 ≤ r := by omega
  rw [dite_eq_left hle] at lo
  have hlt : (⟨j.val+1,by omega⟩ : Fin (r+1)) ≤ C.start i := by
    change j.val+1 ≤ _
    omega
  exact lo.not_ge (h.trans (C.desc.antitone hlt))

/-- The initial law is replaced by the mixture in tests_of_assembly.
The time and the underlying spaces are preserved there. -/
def clockFlag (C : RowClock P r) (hb : 0 < B) : EntropyFlag k r where
  V j := rowSpace P.L (C.n j)
  aboveDiagonal j := by
    rw [← rowSpace_zero P.L]
    exact rowSpace_mono P.L (C.pos j) (rowClock_bound C j)
  growing := fun _ _ h => rowSpace_mono P.L (C.increasing h) (rowClock_bound C _)
  generated j := rowSpace_generated P.L (C.n j)
  time := C.time
  timeRange j := ⟨hb.trans_le (C.low j),(C.high j).trans (by norm_num)⟩
  descending := C.desc
  law _ x := if x = (fun _ => false) then 1 else 0
  nonneg := by intro j x; split <;> simp
  total := by intro j; simp
  supported := by
    intro j x hx
    split
    next e =>
      subst x
      apply False.elim
      apply hx
      have he : liftBits (fun _ : Fin k => false) = 0 := by ext; simp [liftBits]
      rw [he]
      exact Submodule.zero_mem _
    next => rfl

end
end Rigidity
