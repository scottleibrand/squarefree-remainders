import Basic
namespace Sieve.Rem7b10
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr12301 : Nat.Prime 12301 := 
  lucas 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr12437 : Nat.Prime 12437 := 
  lucas 2 [2, 2, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr22013491 : Nat.Prime 22013491 := 
  lucas 3 [2, 3, 5, 59, 12437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr12437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32478036269799751 : PrimeCert.Good 11 32478036269799751 :=
  fun _ => ⟨1, by decide, by decide, success [31, 53, 73, 12301, 22013491] ⟨pr31, pr53, pr73, pr12301, pr22013491, trivial⟩ (by decide +kernel)⟩
theorem item32580162308671639 : PrimeCert.Good 11 32580162308671639 :=
  composite 727 (by decide +kernel)
theorem item32611066372965427 : PrimeCert.Good 11 32611066372965427 :=
  composite 47 (by decide +kernel)
theorem item32624609159156083 : PrimeCert.Good 11 32624609159156083 :=
  composite 41 (by decide +kernel)
theorem item32624694791909431 : PrimeCert.Good 11 32624694791909431 :=
  composite 367 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr333667 : Nat.Prime 333667 := 
  lucas 2 [2, 3, 3, 3, 37, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr37, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr11437 : Nat.Prime 11437 := 
  lucas 2 [2, 2, 3, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33487537 : Nat.Prime 33487537 := 
  lucas 7 [2, 2, 2, 2, 3, 61, 11437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr61, pr11437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1339501481 : Nat.Prime 1339501481 := 
  lucas 3 [2, 2, 2, 5, 33487537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr33487537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32627163168240379 : PrimeCert.Good 11 32627163168240379 :=
  fun _ => ⟨3, by decide, by decide, success [73, 333667, 1339501481] ⟨pr73, pr333667, pr1339501481, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2111 : Nat.Prime 2111 := by norm_num
theorem pr4951 : Nat.Prime 4951 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr12919 : Nat.Prime 12919 := 
  lucas 6 [2, 3, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1472767 : Nat.Prime 1472767 := 
  lucas 5 [2, 3, 19, 12919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr12919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32647946689427983 : PrimeCert.Good 11 32647946689427983 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 101, 2111, 4951, 1472767] ⟨pr3, pr7, pr101, pr2111, pr4951, pr1472767, trivial⟩ (by decide +kernel)⟩
theorem pr6143 : Nat.Prime 6143 := by norm_num
theorem pr42181 : Nat.Prime 42181 := 
  lucas 10 [2, 2, 3, 5, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr126079663 : Nat.Prime 126079663 := 
  lucas 3 [2, 3, 47, 67, 6673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr67, pr6673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32669495365913431 : PrimeCert.Good 11 32669495365913431 :=
  fun _ => ⟨1, by decide, by decide, success [6143, 42181, 126079663] ⟨pr6143, pr42181, pr126079663, trivial⟩ (by decide +kernel)⟩
theorem item32770613046228451 : PrimeCert.Good 11 32770613046228451 :=
  composite 29 (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr138497 : Nat.Prime 138497 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2547869507 : Nat.Prime 2547869507 := 
  lucas 2 [2, 7, 13, 37, 71, 73, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr37, pr71, pr73, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32817122329321051 : PrimeCert.Good 11 32817122329321051 :=
  fun _ => ⟨2, by decide, by decide, success [3, 31, 138497, 2547869507] ⟨pr3, pr31, pr138497, pr2547869507, trivial⟩ (by decide +kernel)⟩
theorem item32946323598975679 : PrimeCert.Good 11 32946323598975679 :=
  composite 998927 (by decide +kernel)
theorem item32950632021735751 : PrimeCert.Good 11 32950632021735751 :=
  composite 61 (by decide +kernel)
theorem item33013903021876807 : PrimeCert.Good 11 33013903021876807 :=
  composite 1153 (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr55987 : Nat.Prime 55987 := 
  lucas 2 [2, 3, 7, 31, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4001 : Nat.Prime 4001 := by norm_num
theorem pr24007 : Nat.Prime 24007 := 
  lucas 17 [2, 3, 4001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr87241439 : Nat.Prime 87241439 := 
  lucas 17 [2, 23, 79, 24007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr79, pr24007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11019175820581009 : Nat.Prime 11019175820581009 := 
  lucas 23 [2, 2, 2, 2, 3, 47, 55987, 87241439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr47, pr55987, pr87241439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33057527461743283 : PrimeCert.Good 11 33057527461743283 :=
  fun _ => ⟨8, by decide, by decide, success [3, 11019175820581009] ⟨pr3, pr11019175820581009, trivial⟩ (by decide +kernel)⟩
theorem item33132969736025623 : PrimeCert.Good 11 33132969736025623 :=
  composite 29 (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr102103 : Nat.Prime 102103 := 
  lucas 5 [2, 3, 7, 11, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr88919 : Nat.Prime 88919 := 
  lucas 23 [2, 23, 1933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28454081 : Nat.Prime 28454081 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 88919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr88919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33140152897936603 : PrimeCert.Good 11 33140152897936603 :=
  fun _ => ⟨1, by decide, by decide, success [11, 17, 61, 102103, 28454081] ⟨pr11, pr17, pr61, pr102103, pr28454081, trivial⟩ (by decide +kernel)⟩
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr3461617 : Nat.Prime 3461617 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 3, 2671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr2671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr4789596491 : Nat.Prime 4789596491 := 
  lucas 2 [2, 5, 7, 17, 1579, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr17, pr1579, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9579192983 : Nat.Prime 9579192983 := 
  lucas 5 [2, 4789596491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4789596491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33159497276234023 : PrimeCert.Good 11 33159497276234023 :=
  fun _ => ⟨9, by decide, by decide, success [3461617, 9579192983] ⟨pr3461617, pr9579192983, trivial⟩ (by decide +kernel)⟩
theorem item33191848578222979 : PrimeCert.Good 11 33191848578222979 :=
  composite 19 (by decide +kernel)
theorem item33225340554987379 : PrimeCert.Good 11 33225340554987379 :=
  composite 571 (by decide +kernel)
theorem item33249404416599331 : PrimeCert.Good 11 33249404416599331 :=
  composite 41 (by decide +kernel)
theorem item33316144246756879 : PrimeCert.Good 11 33316144246756879 :=
  composite 59 (by decide +kernel)
theorem item33340892206201423 : PrimeCert.Good 11 33340892206201423 :=
  composite 1471 (by decide +kernel)
theorem item33376196686914439 : PrimeCert.Good 11 33376196686914439 :=
  composite 2441 (by decide +kernel)
theorem item33379706718711907 : PrimeCert.Good 11 33379706718711907 :=
  composite 1527521 (by decide +kernel)
theorem item33433936962153631 : PrimeCert.Good 11 33433936962153631 :=
  composite 1913 (by decide +kernel)
theorem item33457793629035283 : PrimeCert.Good 11 33457793629035283 :=
  composite 73 (by decide +kernel)
theorem item33465401500526683 : PrimeCert.Good 11 33465401500526683 :=
  composite 29 (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr129287 : Nat.Prime 129287 := 
  lucas 5 [2, 127, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr23751929 : Nat.Prime 23751929 := 
  lucas 3 [2, 2, 2, 29, 37, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr37, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33487244604613879 : PrimeCert.Good 11 33487244604613879 :=
  fun _ => ⟨6, by decide, by decide, success [3, 5, 727, 129287, 23751929] ⟨pr3, pr5, pr727, pr129287, pr23751929, trivial⟩ (by decide +kernel)⟩
theorem item33512524063465939 : PrimeCert.Good 11 33512524063465939 :=
  composite 113 (by decide +kernel)
theorem item33523434759273127 : PrimeCert.Good 11 33523434759273127 :=
  composite 281 (by decide +kernel)
theorem item33527895839961307 : PrimeCert.Good 11 33527895839961307 :=
  composite 41 (by decide +kernel)
theorem item33576808584914179 : PrimeCert.Good 11 33576808584914179 :=
  composite 13 (by decide +kernel)
theorem item33581026546667503 : PrimeCert.Good 11 33581026546667503 :=
  composite 29 (by decide +kernel)
theorem item33592174466616007 : PrimeCert.Good 11 33592174466616007 :=
  composite 11 (by decide +kernel)
theorem item33593043766651279 : PrimeCert.Good 11 33593043766651279 :=
  composite 59 (by decide +kernel)
theorem item33609120611823151 : PrimeCert.Good 11 33609120611823151 :=
  composite 421 (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr353341 : Nat.Prime 353341 := 
  lucas 2 [2, 2, 3, 3, 5, 13, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6101 : Nat.Prime 6101 := by norm_num
theorem pr36607 : Nat.Prime 36607 := 
  lucas 3 [2, 3, 6101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr684550901 : Nat.Prime 684550901 := 
  lucas 10 [2, 2, 5, 5, 11, 17, 36607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr17, pr36607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33621306087523507 : PrimeCert.Good 11 33621306087523507 :=
  fun _ => ⟨3, by decide, by decide, success [139, 353341, 684550901] ⟨pr139, pr353341, pr684550901, trivial⟩ (by decide +kernel)⟩
theorem item33652771301101327 : PrimeCert.Good 11 33652771301101327 :=
  composite 48853433 (by decide +kernel)
theorem item33653433499545427 : PrimeCert.Good 11 33653433499545427 :=
  composite 37 (by decide +kernel)
theorem item33683009312712103 : PrimeCert.Good 11 33683009312712103 :=
  composite 151 (by decide +kernel)
theorem item33699325558737931 : PrimeCert.Good 11 33699325558737931 :=
  composite 1423 (by decide +kernel)
theorem item33704530841228479 : PrimeCert.Good 11 33704530841228479 :=
  composite 31 (by decide +kernel)
theorem pr6661 : Nat.Prime 6661 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr30509 : Nat.Prime 30509 := 
  lucas 2 [2, 2, 29, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2379703 : Nat.Prime 2379703 := 
  lucas 3 [2, 3, 13, 30509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr30509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3912231733 : Nat.Prime 3912231733 := 
  lucas 2 [2, 2, 3, 137, 2379703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr137, pr2379703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33746891367701383 : PrimeCert.Good 11 33746891367701383 :=
  fun _ => ⟨11, by decide, by decide, success [5, 7, 37, 6661, 3912231733] ⟨pr5, pr7, pr37, pr6661, pr3912231733, trivial⟩ (by decide +kernel)⟩
theorem item33802474920470827 : PrimeCert.Good 11 33802474920470827 :=
  composite 1977673 (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr62591 : Nat.Prime 62591 := 
  lucas 7 [2, 5, 11, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125183 : Nat.Prime 125183 := 
  lucas 5 [2, 62591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr62591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1752563 : Nat.Prime 1752563 := 
  lucas 2 [2, 7, 125183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr125183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2368420648453 : Nat.Prime 2368420648453 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 43, 97, 1752563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr43, pr97, pr1752563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33847099487041831 : PrimeCert.Good 11 33847099487041831 :=
  fun _ => ⟨3, by decide, by decide, success [31, 461, 2368420648453] ⟨pr31, pr461, pr2368420648453, trivial⟩ (by decide +kernel)⟩
theorem item33876112383374587 : PrimeCert.Good 11 33876112383374587 :=
  composite 23 (by decide +kernel)
theorem item33893637207105103 : PrimeCert.Good 11 33893637207105103 :=
  composite 47 (by decide +kernel)
theorem item33937319660175439 : PrimeCert.Good 11 33937319660175439 :=
  composite 109 (by decide +kernel)
theorem item33956806927939387 : PrimeCert.Good 11 33956806927939387 :=
  composite 53 (by decide +kernel)
theorem item33957672669019087 : PrimeCert.Good 11 33957672669019087 :=
  composite 19 (by decide +kernel)
theorem pr11047 : Nat.Prime 11047 := 
  lucas 3 [2, 3, 7, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13433153 : Nat.Prime 13433153 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 11047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr11047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8713 : Nat.Prime 8713 := by norm_num
theorem pr139409 : Nat.Prime 139409 := 
  lucas 3 [2, 2, 2, 2, 8713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278819 : Nat.Prime 278819 := 
  lucas 2 [2, 139409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3345829 : Nat.Prime 3345829 := 
  lucas 2 [2, 2, 3, 278819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr278819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr361349533 : Nat.Prime 361349533 := 
  lucas 2 [2, 2, 3, 3, 3, 3345829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3345829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33978444942872851 : PrimeCert.Good 11 33978444942872851 :=
  fun _ => ⟨3, by decide, by decide, success [7, 13433153, 361349533] ⟨pr7, pr13433153, pr361349533, trivial⟩ (by decide +kernel)⟩
theorem item34031945960124379 : PrimeCert.Good 11 34031945960124379 :=
  composite 31 (by decide +kernel)
theorem item34112371710039487 : PrimeCert.Good 11 34112371710039487 :=
  composite 467 (by decide +kernel)
theorem item34113025737989179 : PrimeCert.Good 11 34113025737989179 :=
  composite 787350719 (by decide +kernel)
theorem item34135196785565803 : PrimeCert.Good 11 34135196785565803 :=
  composite 29 (by decide +kernel)
theorem item34174020128766883 : PrimeCert.Good 11 34174020128766883 :=
  composite 1699 (by decide +kernel)
theorem item34174193428171231 : PrimeCert.Good 11 34174193428171231 :=
  composite 449 (by decide +kernel)
theorem item34220057159566807 : PrimeCert.Good 11 34220057159566807 :=
  composite 317 (by decide +kernel)
theorem item34274481542902087 : PrimeCert.Good 11 34274481542902087 :=
  composite 19 (by decide +kernel)
theorem item34300469330251279 : PrimeCert.Good 11 34300469330251279 :=
  composite 1270567 (by decide +kernel)
theorem item34322506222219639 : PrimeCert.Good 11 34322506222219639 :=
  composite 433 (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr16427 : Nat.Prime 16427 := 
  lucas 2 [2, 43, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98563 : Nat.Prime 98563 := 
  lucas 2 [2, 3, 16427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr16427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093260797 : Nat.Prime 1093260797 := 
  lucas 2 [2, 2, 47, 59, 98563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr59, pr98563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80901298979 : Nat.Prime 80901298979 := 
  lucas 2 [2, 37, 1093260797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr1093260797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34365981891992479 : PrimeCert.Good 11 34365981891992479 :=
  fun _ => ⟨11, by decide, by decide, success [421, 1009, 80901298979] ⟨pr421, pr1009, pr80901298979, trivial⟩ (by decide +kernel)⟩
theorem item34382718651815503 : PrimeCert.Good 11 34382718651815503 :=
  composite 110339 (by decide +kernel)
theorem item34385878352140207 : PrimeCert.Good 11 34385878352140207 :=
  composite 1194731 (by decide +kernel)
theorem item34420724850629779 : PrimeCert.Good 11 34420724850629779 :=
  composite 82301 (by decide +kernel)
theorem item34459511884741987 : PrimeCert.Good 11 34459511884741987 :=
  composite 103 (by decide +kernel)
def entries : List ℕ := [32478036269799751, 32580162308671639, 32611066372965427, 32624609159156083, 32624694791909431, 32627163168240379, 32647946689427983, 32669495365913431, 32770613046228451, 32817122329321051, 32946323598975679, 32950632021735751, 33013903021876807, 33057527461743283, 33132969736025623, 33140152897936603, 33159497276234023, 33191848578222979, 33225340554987379, 33249404416599331, 33316144246756879, 33340892206201423, 33376196686914439, 33379706718711907, 33433936962153631, 33457793629035283, 33465401500526683, 33487244604613879, 33512524063465939, 33523434759273127, 33527895839961307, 33576808584914179, 33581026546667503, 33592174466616007, 33593043766651279, 33609120611823151, 33621306087523507, 33652771301101327, 33653433499545427, 33683009312712103, 33699325558737931, 33704530841228479, 33746891367701383, 33802474920470827, 33847099487041831, 33876112383374587, 33893637207105103, 33937319660175439, 33956806927939387, 33957672669019087, 33978444942872851, 34031945960124379, 34112371710039487, 34113025737989179, 34135196785565803, 34174020128766883, 34174193428171231, 34220057159566807, 34274481542902087, 34300469330251279, 34322506222219639, 34365981891992479, 34382718651815503, 34385878352140207, 34420724850629779, 34459511884741987]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item32478036269799751 (
  cons item32580162308671639 (
  cons item32611066372965427 (
  cons item32624609159156083 (
  cons item32624694791909431 (
  cons item32627163168240379 (
  cons item32647946689427983 (
  cons item32669495365913431 (
  cons item32770613046228451 (
  cons item32817122329321051 (
  cons item32946323598975679 (
  cons item32950632021735751 (
  cons item33013903021876807 (
  cons item33057527461743283 (
  cons item33132969736025623 (
  cons item33140152897936603 (
  cons item33159497276234023 (
  cons item33191848578222979 (
  cons item33225340554987379 (
  cons item33249404416599331 (
  cons item33316144246756879 (
  cons item33340892206201423 (
  cons item33376196686914439 (
  cons item33379706718711907 (
  cons item33433936962153631 (
  cons item33457793629035283 (
  cons item33465401500526683 (
  cons item33487244604613879 (
  cons item33512524063465939 (
  cons item33523434759273127 (
  cons item33527895839961307 (
  cons item33576808584914179 (
  cons item33581026546667503 (
  cons item33592174466616007 (
  cons item33593043766651279 (
  cons item33609120611823151 (
  cons item33621306087523507 (
  cons item33652771301101327 (
  cons item33653433499545427 (
  cons item33683009312712103 (
  cons item33699325558737931 (
  cons item33704530841228479 (
  cons item33746891367701383 (
  cons item33802474920470827 (
  cons item33847099487041831 (
  cons item33876112383374587 (
  cons item33893637207105103 (
  cons item33937319660175439 (
  cons item33956806927939387 (
  cons item33957672669019087 (
  cons item33978444942872851 (
  cons item34031945960124379 (
  cons item34112371710039487 (
  cons item34113025737989179 (
  cons item34135196785565803 (
  cons item34174020128766883 (
  cons item34174193428171231 (
  cons item34220057159566807 (
  cons item34274481542902087 (
  cons item34300469330251279 (
  cons item34322506222219639 (
  cons item34365981891992479 (
  cons item34382718651815503 (
  cons item34385878352140207 (
  cons item34420724850629779 (
  cons item34459511884741987 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b10
