import Basic
namespace Sieve.Rem14b4
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr29007683 : Nat.Prime 29007683 := 
  lucas 2 [2, 11, 1087, 1213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1087, pr1213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr62459 : Nat.Prime 62459 := 
  lucas 6 [2, 11, 17, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8244589 : Nat.Prime 8244589 := 
  lucas 7 [2, 2, 3, 11, 62459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr62459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1813809581 : Nat.Prime 1813809581 := 
  lucas 2 [2, 2, 5, 11, 8244589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr8244589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item52614413348010887 : Certify.Good 14 52614413348010887 :=
  ⟨6, by decide, by decide, by decide, success [29007683, 1813809581] ⟨pr29007683, pr1813809581, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr16931 : Nat.Prime 16931 := 
  lucas 2 [2, 5, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1060896461 : Nat.Prime 1060896461 := 
  lucas 2 [2, 2, 5, 13, 241, 16931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr241, pr16931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr256736943563 : Nat.Prime 256736943563 := 
  lucas 2 [2, 11, 11, 1060896461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr1060896461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1540421661379 : Nat.Prime 1540421661379 := 
  lucas 2 [2, 3, 256736943563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr256736943563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138637949524111 : Nat.Prime 138637949524111 := 
  lucas 3 [2, 3, 3, 5, 1540421661379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr1540421661379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item55316541860120353 : Certify.Good 14 55316541860120353 :=
  ⟨6, by decide, by decide, by decide, success [3, 7, 19, 138637949524111] ⟨pr3, pr7, pr19, pr138637949524111, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr67307 : Nat.Prime 67307 := 
  lucas 2 [2, 73, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr538457 : Nat.Prime 538457 := 
  lucas 3 [2, 2, 2, 67307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr67307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93384597511 : Nat.Prime 93384597511 := 
  lucas 12 [2, 3, 3, 5, 41, 47, 538457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr41, pr47, pr538457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78256292714219 : Nat.Prime 78256292714219 := 
  lucas 2 [2, 419, 93384597511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr419, pr93384597511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item55483711534381783 : Certify.Good 14 55483711534381783 :=
  ⟨9, by decide, by decide, by decide, success [709, 78256292714219] ⟨pr709, pr78256292714219, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr3499597 : Nat.Prime 3499597 := 
  lucas 2 [2, 2, 3, 3, 41, 2371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr2371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr188519 : Nat.Prime 188519 := 
  lucas 7 [2, 11, 11, 19, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr19, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5655571 : Nat.Prime 5655571 := 
  lucas 2 [2, 3, 5, 188519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr188519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item55556759588817937 : Certify.Good 14 55556759588817937 :=
  ⟨7, by decide, by decide, by decide, success [7, 401, 3499597, 5655571] ⟨pr7, pr401, pr3499597, pr5655571, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31511 : Nat.Prime 31511 := 
  lucas 7 [2, 5, 23, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117041 : Nat.Prime 117041 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21301463 : Nat.Prime 21301463 := 
  lucas 7 [2, 7, 13, 117041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr117041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr553838039 : Nat.Prime 553838039 := 
  lucas 19 [2, 13, 21301463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr21301463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item56631709000286653 : Certify.Good 14 56631709000286653 :=
  ⟨11, by decide, by decide, by decide, success [5, 11, 59, 31511, 553838039] ⟨pr5, pr11, pr59, pr31511, pr553838039, trivial⟩ (by decide +kernel)⟩
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr10224061 : Nat.Prime 10224061 := 
  lucas 14 [2, 2, 3, 5, 7, 11, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr14717 : Nat.Prime 14717 := 
  lucas 2 [2, 2, 13, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr10978883 : Nat.Prime 10978883 := 
  lucas 2 [2, 373, 14717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr373, pr14717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1119846067 : Nat.Prime 1119846067 := 
  lucas 5 [2, 3, 17, 10978883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr10978883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57246872498090437 : Certify.Good 14 57246872498090437 :=
  ⟨1, by decide, by decide, by decide, success [5, 10224061, 1119846067] ⟨pr5, pr10224061, pr1119846067, trivial⟩ (by decide +kernel)⟩
theorem pr6203 : Nat.Prime 6203 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr5930069 : Nat.Prime 5930069 := 
  lucas 2 [2, 2, 239, 6203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr239, pr6203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6563 : Nat.Prime 6563 := by norm_num
theorem pr13127 : Nat.Prime 13127 := 
  lucas 5 [2, 6563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236287 : Nat.Prime 236287 := 
  lucas 3 [2, 3, 3, 13127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr465012817 : Nat.Prime 465012817 := 
  lucas 5 [2, 2, 2, 2, 3, 41, 236287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr41, pr236287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57908719904582857 : Certify.Good 14 57908719904582857 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 5930069, 465012817] ⟨pr3, pr7, pr5930069, pr465012817, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr3027457 : Nat.Prime 3027457 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr6224287 : Nat.Prime 6224287 := 
  lucas 3 [2, 3, 19, 71, 769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr71, pr769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24897149 : Nat.Prime 24897149 := 
  lucas 2 [2, 2, 6224287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6224287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58114162023491767 : Certify.Good 14 58114162023491767 :=
  ⟨6, by decide, by decide, by decide, success [3, 257, 3027457, 24897149] ⟨pr3, pr257, pr3027457, pr24897149, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr7457 : Nat.Prime 7457 := by norm_num
theorem pr104399 : Nat.Prime 104399 := 
  lucas 7 [2, 7, 7457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32154893 : Nat.Prime 32154893 := 
  lucas 5 [2, 2, 7, 11, 104399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr104399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr99251 : Nat.Prime 99251 := 
  lucas 10 [2, 5, 5, 5, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198503 : Nat.Prime 198503 := 
  lucas 5 [2, 99251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr99251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1672304793996899 : Nat.Prime 1672304793996899 := 
  lucas 2 [2, 131, 198503, 32154893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr131, pr198503, pr32154893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58530667789907849 : Certify.Good 14 58530667789907849 :=
  ⟨14, by decide, by decide, by decide, success [5, 7, 1672304793996899] ⟨pr5, pr7, pr1672304793996899, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr6357397 : Nat.Prime 6357397 := 
  lucas 2 [2, 2, 3, 563, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr563, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr80510075609 : Nat.Prime 80510075609 := 
  lucas 3 [2, 2, 2, 1583, 6357397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1583, pr6357397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8388344777701711 : Nat.Prime 8388344777701711 := 
  lucas 14 [2, 3, 5, 23, 151, 80510075609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr151, pr80510075609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58718413443916073 : Certify.Good 14 58718413443916073 :=
  ⟨12, by decide, by decide, by decide, success [7, 8388344777701711] ⟨pr7, pr8388344777701711, trivial⟩ (by decide +kernel)⟩
theorem pr7873 : Nat.Prime 7873 := by norm_num
theorem pr173207 : Nat.Prime 173207 := 
  lucas 5 [2, 11, 7873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr7873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22170497 : Nat.Prime 22170497 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 173207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr173207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2206851271381 : Nat.Prime 2206851271381 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 79, 22170497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr79, pr22170497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11824309112059399 : Nat.Prime 11824309112059399 := 
  lucas 6 [2, 3, 19, 47, 2206851271381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr47, pr2206851271381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item59121545560296997 : Certify.Good 14 59121545560296997 :=
  ⟨1, by decide, by decide, by decide, success [5, 11824309112059399] ⟨pr5, pr11824309112059399, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr7446853 : Nat.Prime 7446853 := 
  lucas 5 [2, 2, 3, 3, 7, 29, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr29, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5853226459 : Nat.Prime 5853226459 := 
  lucas 2 [2, 3, 131, 7446853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr131, pr7446853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12282398695112683 : Nat.Prime 12282398695112683 := 
  lucas 5 [2, 3, 19, 79, 233, 5853226459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr79, pr233, pr5853226459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61411993475563417 : Certify.Good 14 61411993475563417 :=
  ⟨1, by decide, by decide, by decide, success [5, 12282398695112683] ⟨pr5, pr12282398695112683, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr9316009 : Nat.Prime 9316009 := 
  lucas 21 [2, 2, 2, 3, 3, 13, 37, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr37, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr652120631 : Nat.Prime 652120631 := 
  lucas 13 [2, 5, 7, 9316009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr9316009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5951252878507 : Nat.Prime 5951252878507 := 
  lucas 3 [2, 3, 3, 3, 13, 13, 652120631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr13, pr652120631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1428300690841681 : Nat.Prime 1428300690841681 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 5951252878507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5951252878507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61416929706193307 : Certify.Good 14 61416929706193307 :=
  ⟨10, by decide, by decide, by decide, success [43, 1428300690841681] ⟨pr43, pr1428300690841681, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr6596533 : Nat.Prime 6596533 := 
  lucas 2 [2, 2, 3, 3, 3, 103, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr103, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr343019717 : Nat.Prime 343019717 := 
  lucas 2 [2, 2, 13, 6596533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr6596533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr102393443642803 : Nat.Prime 102393443642803 := 
  lucas 3 [2, 3, 13, 43, 89, 343019717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr43, pr89, pr343019717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12287213237136361 : Nat.Prime 12287213237136361 := 
  lucas 7 [2, 2, 2, 3, 5, 102393443642803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr102393443642803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61436066185681933 : Certify.Good 14 61436066185681933 :=
  ⟨7, by decide, by decide, by decide, success [5, 12287213237136361] ⟨pr5, pr12287213237136361, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr58057 : Nat.Prime 58057 := 
  lucas 7 [2, 2, 2, 3, 41, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr12653 : Nat.Prime 12653 := 
  lucas 2 [2, 2, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10704439 : Nat.Prime 10704439 := 
  lucas 3 [2, 3, 3, 47, 12653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr12653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr742032332337463 : Nat.Prime 742032332337463 := 
  lucas 3 [2, 3, 199, 58057, 10704439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr199, pr58057, pr10704439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item61588683584009941 : Certify.Good 14 61588683584009941 :=
  ⟨9, by decide, by decide, by decide, success [83, 742032332337463] ⟨pr83, pr742032332337463, trivial⟩ (by decide +kernel)⟩
theorem pr4493 : Nat.Prime 4493 := by norm_num
theorem pr2833 : Nat.Prime 2833 := by norm_num
theorem pr254971 : Nat.Prime 254971 := 
  lucas 2 [2, 3, 3, 5, 2833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr2833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr7208540113 : Nat.Prime 7208540113 := 
  lucas 5 [2, 2, 2, 2, 3, 19, 31, 254971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr31, pr254971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3692228662958827 : Nat.Prime 3692228662958827 := 
  lucas 2 [2, 3, 19, 4493, 7208540113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr4493, pr7208540113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62767887270300571 : Certify.Good 14 62767887270300571 :=
  ⟨9, by decide, by decide, by decide, success [17, 3692228662958827] ⟨pr17, pr3692228662958827, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr17333 : Nat.Prime 17333 := 
  lucas 2 [2, 2, 7, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8527837 : Nat.Prime 8527837 := 
  lucas 5 [2, 2, 3, 41, 17333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr17333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr7406893073 : Nat.Prime 7406893073 := 
  lucas 3 [2, 2, 2, 2, 151, 1051, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr151, pr1051, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63164776802973133 : Certify.Good 14 63164776802973133 :=
  ⟨5, by decide, by decide, by decide, success [8527837, 7406893073] ⟨pr8527837, pr7406893073, trivial⟩ (by decide +kernel)⟩
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr142559 : Nat.Prime 142559 := 
  lucas 7 [2, 13, 5483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr5483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2566063 : Nat.Prime 2566063 := 
  lucas 3 [2, 3, 3, 142559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr142559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr10937 : Nat.Prime 10937 := 
  lucas 3 [2, 2, 2, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12293189 : Nat.Prime 12293189 := 
  lucas 2 [2, 2, 281, 10937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr281, pr10937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1942323863 : Nat.Prime 1942323863 := 
  lucas 5 [2, 79, 12293189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr12293189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64793630185205989 : Certify.Good 14 64793630185205989 :=
  ⟨13, by decide, by decide, by decide, success [13, 2566063, 1942323863] ⟨pr13, pr2566063, pr1942323863, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr147811 : Nat.Prime 147811 := 
  lucas 3 [2, 3, 5, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32814043 : Nat.Prime 32814043 := 
  lucas 3 [2, 3, 37, 147811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr147811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr66913213 : Nat.Prime 66913213 := 
  lucas 2 [2, 2, 3, 19, 269, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr269, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr669132131 : Nat.Prime 669132131 := 
  lucas 2 [2, 5, 66913213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr66913213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65870791557947923 : Certify.Good 14 65870791557947923 :=
  ⟨10, by decide, by decide, by decide, success [3, 32814043, 669132131] ⟨pr3, pr32814043, pr669132131, trivial⟩ (by decide +kernel)⟩
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr26717 : Nat.Prime 26717 := 
  lucas 2 [2, 2, 6679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1873 : Nat.Prime 1873 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr353525745709 : Nat.Prime 353525745709 := 
  lucas 2 [2, 2, 3, 3, 23, 37, 61, 101, 1873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr37, pr61, pr101, pr1873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item66116031436751503 : Certify.Good 14 66116031436751503 :=
  ⟨5, by decide, by decide, by decide, success [7, 26717, 353525745709] ⟨pr7, pr26717, pr353525745709, trivial⟩ (by decide +kernel)⟩
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr103811 : Nat.Prime 103811 := 
  lucas 2 [2, 5, 7, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3581 : Nat.Prime 3581 := by norm_num
theorem pr988357 : Nat.Prime 988357 := 
  lucas 6 [2, 2, 3, 23, 3581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr3581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr638854197661 : Nat.Prime 638854197661 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 5, 7, 19, 988357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr7, pr19, pr988357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item66320093113386583 : Certify.Good 14 66320093113386583 :=
  ⟨9, by decide, by decide, by decide, success [103811, 638854197661] ⟨pr103811, pr638854197661, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr1166929 : Nat.Prime 1166929 := 
  lucas 31 [2, 2, 2, 2, 3, 7, 23, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr23, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr31449853 : Nat.Prime 31449853 := 
  lucas 2 [2, 2, 3, 3, 7, 37, 3373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr37, pr3373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item66830236576330873 : Certify.Good 14 66830236576330873 :=
  ⟨12, by decide, by decide, by decide, success [3, 607, 1166929, 31449853] ⟨pr3, pr607, pr1166929, pr31449853, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [52614413348010887, 55316541860120353, 55483711534381783, 55556759588817937, 56631709000286653, 57246872498090437, 57908719904582857, 58114162023491767, 58530667789907849, 58718413443916073, 59121545560296997, 61411993475563417, 61416929706193307, 61436066185681933, 61588683584009941, 62767887270300571, 63164776802973133, 64793630185205989, 65870791557947923, 66116031436751503, 66320093113386583, 66830236576330873]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item52614413348010887 (
  cons item55316541860120353 (
  cons item55483711534381783 (
  cons item55556759588817937 (
  cons item56631709000286653 (
  cons item57246872498090437 (
  cons item57908719904582857 (
  cons item58114162023491767 (
  cons item58530667789907849 (
  cons item58718413443916073 (
  cons item59121545560296997 (
  cons item61411993475563417 (
  cons item61416929706193307 (
  cons item61436066185681933 (
  cons item61588683584009941 (
  cons item62767887270300571 (
  cons item63164776802973133 (
  cons item64793630185205989 (
  cons item65870791557947923 (
  cons item66116031436751503 (
  cons item66320093113386583 (
  cons item66830236576330873 (nil))))))))))))))))))))))
end Sieve.Rem14b4
