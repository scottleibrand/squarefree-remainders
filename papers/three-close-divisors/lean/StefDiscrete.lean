import StefSplit
import StefLocal
namespace StefGrid
open Real Filter Topology StefOrder StefPrime.Compare
noncomputable section

theorem bridge (h : Decay) : Soft test := by
  refine ⟨fun s y => chunk_pos _ (le_max_left _ _) y,
    continuous_test,test_shift,?_,decay h,?_⟩
  · intro y
    rw [freeze le_rfl,chunk_zero,path]
    simp [top,max_comm]
  intro s hs y
  let n := ⌈s⌉₊ - 1
  have e : ((n:ℕ):ℝ)+1 = ⌈s⌉₊ := by
    have a : n+1 = ⌈s⌉₊ := Nat.sub_add_cancel (Nat.ceil_pos.mpr hs)
    exact_mod_cast a
  have upper : s ≤ (n:ℝ)+1 := e.symm ▸ Nat.le_ceil s
  have lower : (n:ℝ) < s := by linarith only [Nat.ceil_lt_add_one hs.le,e]
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds (sub_pos.mpr lower)).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))]
      with u hu lt
  have up : 0 < u := hu
  have yl : (n:ℝ) ≤ s-u := by linarith only [lt]
  have yu : s-u ≤ (n:ℝ)+1 := by linarith only [up,upper]
  rw [at_time lower.le upper,at_time yl yu,at_time yl yu,sub_right_comm s u (n:ℝ)]
  have q := chunk_split n y up.le (le_of_lt lt)
  unfold zeroK oneK penalty at q
  simpa only [mul_assoc] using q

theorem boxes (h : Decay) : StefPrime.BoxBound := fromSoft (bridge h)
end
end StefGrid
#print axioms StefGrid.bridge
#print axioms StefGrid.boxes
