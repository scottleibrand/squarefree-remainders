import Rigidity.MemorySchedule
import Rigidity.MemorySwitch

/-! Return to unit intensity. The same transformed durations work
simultaneously for every coordinate in the deletion schedule. -/
namespace Rigidity
open Finset Real Filter
open scoped Classical Topology
noncomputable section

variable {k n : ℕ}
variable {L : SplitRows k} {p q c d : Prices k} {A B D T : SplitSet k}
  {τ σ : Equiv.Perm (Slot k)} {u v w i : Slot k}

variable {e : ℝ}

theorem MemorySchedule.switch (F : MemorySchedule L A p e 1) (hv : v ∈ A) :
    ∃ m ≤ F.idx v + 1,
      (∀ j < m, F.f j v ≤ -(1/10)) ∧
      (∀ j, m ≤ j → j < F.idx v + 1 → 39/1000 ≤ F.f j v) := by
  have hm : splitBottom L v (memorySlice A F.idx (F.idx v + 1)) := by
    intro w hw hd
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    exact (F.parent v w hd.1 hw).not_ge (Nat.le_of_succ_le h)
  have hx : ∃ m, splitBottom L v (memorySlice A F.idx m) := ⟨_,hm⟩
  have h := Nat.find_min' hx hm
  refine ⟨Nat.find hx,h,?_,?_⟩
  · intro j hj
    have he := hj.trans_le h
    exact (F.score j (he.trans_le (F.bound _ hv))).low _
      (mem_filter.mpr ⟨hv,Nat.lt_succ_iff.mp he⟩) (Nat.find_min hx hj)
  intro j hj ht
  refine ((F.score j (ht.trans_le (F.bound _ hv))).high _
    (mem_filter.mpr ⟨hv,Nat.lt_succ_iff.mp ht⟩) ?_).1
  intro w hw
  have hw' := mem_filter.mp hw
  exact Nat.find_spec hx w (mem_filter.mpr ⟨hw'.1,hj.trans hw'.2⟩)

theorem MemorySchedule.changed (F : MemorySchedule L A p e 1)
    (he : 0 < e) (he' : e ≤ 1/1000000) (hv : v ∈ A) :
    1 ≤ ∑ j ∈ range A.card,
      (memoryClock e (F.t (j+1))-memoryClock e (F.t j)) * F.f j v := by
  have hs : range (F.idx v + 1) ⊆ range A.card := range_mono (F.bound _ hv)
  have hem (j) (hj : j < F.idx v+1) : v ∈ memorySlice A F.idx j :=
    mem_filter.mpr ⟨hv,Nat.lt_succ_iff.mp hj⟩
  have heo (j) (hj : j ∉ range (F.idx v+1)) : v ∉ memorySlice A F.idx j :=
    fun h => hj (mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2))
  have hp : 1 ≤ ∑ j ∈ range (F.idx v + 1), (F.t (j+1)-F.t j)*(F.f j v + 2*e) := by
    have h := F.pay v
    rw [←sum_subset hs (fun j _ hj => by simp [memoryPay,heo _ hj])] at h
    refine le_of_eq (h.symm.trans (sum_congr rfl fun j hj => ?_))
    simp [memoryPay,hem _ (mem_range.mp hj)]
  obtain ⟨m,hm,hl,hu⟩ := F.switch hv
  rw [←sum_subset hs (fun j hj h => by
    rw [(F.score j (mem_range.mp hj)).off v (heo _ h),mul_zero])]
  exact memory_switch he he' F.mono F.zero hm hl hu
    (fun j hj => (F.score j (hj.trans_le (F.bound _ hv))).pay_bound he' (hem _ hj)) hp

end
end Rigidity
