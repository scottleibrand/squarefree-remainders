import Model

-- Concrete CRT witnesses from check.py. Lean checks each integer directly.
namespace SquareCost
open ShiftGap Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

def Possible (k c : ℕ) := ∃ (n : ℕ) (s : Finset ℕ), 2^k < n ∧ Odd n ∧
  s.card = c ∧ (∀ p ∈ s, Allowed p) ∧ covers s n k

theorem example60 : Possible 60 47 := by
  refine ⟨97437483485102188302964866600095288397026293310083468012854258522116034513741952656754190109304493627523446299194917806536567307260932296458977266850800496372026995596692663, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example61 : Possible 61 47 := by
  refine ⟨93852859528226809178250947986524053723752730832686190232999505979376701693330142057850795329742339436620629526236496731557813943806713506509124491041753517864684155723996651, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example62 : Possible 62 47 := by
  refine ⟨86683611614476050928823110759381584377205605877891634673290000893898036052506520860044005770618031054814995980319654581600307216898275926609418939423659560849998475978604627, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example63 : Possible 63 48 := by
  refine ⟨5495592861372660632376609654377759653061096572283458864751447916075792005163234551264480303196874360697499954540139557716936218625812671605009363062258223568064233678249865939529, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example64 : Possible 64 49 := by
  refine ⟨198930080483492728678306131142254614398337889269908287868505331932644447362746643460975243056347631200574739537391987803376468407266776467158976630607643762238545013144729295380303033, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example65 : Possible 65 49 := by
  refine ⟨363972462451796403840929752869429031833991848065441355629455566112695813444669794936574816222500927052600860876127073451751366639214566154585672742333561745592910591195437542910168927, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

theorem example66 : Possible 66 50 := by
  refine ⟨15040624509097947714935315797116142409277393066291792387019099906277942385486623275947207824461070394981564786047486624867432157439969182762137082661000620752536645538923979098370452811857, {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233}, by decide +kernel, ?_, by decide +kernel, ?_, ?_⟩
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · unfold Allowed
    decide +kernel
  · unfold covers Blocks Hit Nat.ModEq
    decide +kernel

end SquareCost
