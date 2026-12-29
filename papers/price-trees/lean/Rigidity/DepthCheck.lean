import Rigidity.DepthProfile

/-! The 64 suffix tests. The fixed-size groups bound peak kernel memory. -/
namespace Rigidity
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem cert0 : [0,1,2,3].all suffixOK = true := by decide +kernel
private theorem cert1 : [4,5,6,7].all suffixOK = true := by decide +kernel
private theorem cert2 : [8,9,10,11].all suffixOK = true := by decide +kernel
private theorem cert3 : [12,13,14,15].all suffixOK = true := by decide +kernel
private theorem cert4 : [16,17,18,19].all suffixOK = true := by decide +kernel
private theorem cert5 : [20,21,22,23].all suffixOK = true := by decide +kernel
private theorem cert6 : [24,25,26,27].all suffixOK = true := by decide +kernel
private theorem cert7 : [28,29,30,31].all suffixOK = true := by decide +kernel
private theorem cert8 : [32,33,34,35].all suffixOK = true := by decide +kernel
private theorem cert9 : [36,37,38,39].all suffixOK = true := by decide +kernel
private theorem cert10 : [40,41,42,43].all suffixOK = true := by decide +kernel
private theorem cert11 : [44,45,46,47].all suffixOK = true := by decide +kernel
private theorem cert12 : [48,49,50,51].all suffixOK = true := by decide +kernel
private theorem cert13 : [52,53,54,55].all suffixOK = true := by decide +kernel
private theorem cert14 : [56,57,58,59].all suffixOK = true := by decide +kernel
private theorem cert15 : [60,61,62,63].all suffixOK = true := by decide +kernel

theorem depthChecked (g : ℕ) (hg : g < 64) : suffixOK g = true := by
  let groups : List (List ℕ) := [[0,1,2,3],
    [4,5,6,7],
    [8,9,10,11],
    [12,13,14,15],
    [16,17,18,19],
    [20,21,22,23],
    [24,25,26,27],
    [28,29,30,31],
    [32,33,34,35],
    [36,37,38,39],
    [40,41,42,43],
    [44,45,46,47],
    [48,49,50,51],
    [52,53,54,55],
    [56,57,58,59],
    [60,61,62,63]]
  have cover : List.range 64 = groups.flatten := by decide +kernel
  have h : groups.flatten.all suffixOK = true := by
    simp only [groups,List.flatten_cons,List.flatten_nil,List.all_append,
      cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10,cert11,cert12,cert13,cert14,cert15,List.all_nil,Bool.and_self]
  rw [← cover] at h
  exact List.all_eq_true.mp h g (List.mem_range.mpr hg)

end Rigidity
