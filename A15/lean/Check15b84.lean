import Extra
namespace Sieve.Check15b84
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr139831 : Nat.Prime 139831 := 
  lucas 12 [2, 3, 5, 59, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24889919 : Nat.Prime 24889919 := 
  lucas 13 [2, 89, 139831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr139831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49779839 : Nat.Prime 49779839 := 
  lucas 7 [2, 24889919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr24889919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr55039573 : Nat.Prime 55039573 := 
  lucas 5 [2, 2, 3, 3, 7, 37, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr37, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1443906790513729733 : Extra.Classified 1443906790513729733 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 31, 49779839, 55039573] ⟨pr17, pr31, pr49779839, pr55039573, trivial⟩ (by decide +kernel)⟩
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr440131 : Nat.Prime 440131 := 
  lucas 2 [2, 3, 5, 17, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr2645864587 : Nat.Prime 2645864587 := 
  lucas 2 [2, 3, 3, 233, 761, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr233, pr761, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46581081061635881 : Nat.Prime 46581081061635881 := 
  lucas 7 [2, 2, 2, 5, 440131, 2645864587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr440131, pr2645864587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1444013512910712823 : Extra.Classified 1444013512910712823 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 46581081061635881] ⟨pr31, pr46581081061635881, trivial⟩ (by decide +kernel)⟩
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5443 : Nat.Prime 5443 := by norm_num
theorem pr21773 : Nat.Prime 21773 := 
  lucas 2 [2, 2, 5443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr13591 : Nat.Prime 13591 := 
  lucas 3 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81547 : Nat.Prime 81547 := 
  lucas 3 [2, 3, 13591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326189 : Nat.Prime 326189 := 
  lucas 2 [2, 2, 81547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr81547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91617258951301 : Nat.Prime 91617258951301 := 
  lucas 7 [2, 2, 3, 5, 5, 43, 21773, 326189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr43, pr21773, pr326189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1444895790920968079 : Extra.Classified 1444895790920968079 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 751, 91617258951301] ⟨pr3, pr7, pr751, pr91617258951301, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3051953 : Nat.Prime 3051953 := 
  lucas 3 [2, 2, 2, 2, 53, 59, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr53, pr59, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr21503 : Nat.Prime 21503 := 
  lucas 5 [2, 13, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3849166019 : Nat.Prime 3849166019 := 
  lucas 2 [2, 37, 41, 59, 21503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr41, pr59, pr21503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1444939274839770209 : Extra.Classified 1444939274839770209 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 41, 3051953, 3849166019] ⟨pr3, pr41, pr3051953, pr3849166019, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr5347 : Nat.Prime 5347 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1611289 : Nat.Prime 1611289 := 
  lucas 19 [2, 2, 2, 3, 3, 7, 23, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr23, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12301 : Nat.Prime 12301 := 
  lucas 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79281863957 : Nat.Prime 79281863957 := 
  lucas 2 [2, 2, 12301, 1611289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12301, pr1611289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1445143711504671823 : Extra.Classified 1445143711504671823 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 487, 5347, 79281863957] ⟨pr7, pr487, pr5347, pr79281863957, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr1728253 : Nat.Prime 1728253 := 
  lucas 2 [2, 2, 3, 3, 61, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr61, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6913013 : Nat.Prime 6913013 := 
  lucas 2 [2, 2, 1728253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1728253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr32381 : Nat.Prime 32381 := 
  lucas 2 [2, 2, 5, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr18521933 : Nat.Prime 18521933 := 
  lucas 2 [2, 2, 11, 13, 32381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr32381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447262835930500089 : Extra.Classified 1447262835930500089 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [89, 127, 6913013, 18521933] ⟨pr89, pr127, pr6913013, pr18521933, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr8787269 : Nat.Prime 8787269 := 
  lucas 2 [2, 2, 7, 7, 107, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr107, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7691 : Nat.Prime 7691 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr1784599 : Nat.Prime 1784599 := 
  lucas 3 [2, 3, 283, 1051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr283, pr1051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27450701819 : Nat.Prime 27450701819 := 
  lucas 2 [2, 7691, 1784599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7691, pr1784599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54901403639 : Nat.Prime 54901403639 := 
  lucas 11 [2, 27450701819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27450701819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447300206760415737 : Extra.Classified 1447300206760415737 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 8787269, 54901403639] ⟨pr3, pr8787269, pr54901403639, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr5119 : Nat.Prime 5119 := by norm_num
theorem pr143333 : Nat.Prime 143333 := 
  lucas 2 [2, 2, 7, 5119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr5119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127566371 : Nat.Prime 127566371 := 
  lucas 2 [2, 5, 89, 143333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr89, pr143333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr53474547059491 : Nat.Prime 53474547059491 := 
  lucas 3 [2, 3, 5, 89, 157, 127566371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr89, pr157, pr127566371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111334006977860263 : Nat.Prime 111334006977860263 := 
  lucas 5 [2, 3, 347, 53474547059491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr347, pr53474547059491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447342090712183423 : Extra.Classified 1447342090712183423 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 111334006977860263] ⟨pr13, pr111334006977860263, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr23431 : Nat.Prime 23431 := 
  lucas 3 [2, 3, 5, 11, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1198917409 : Nat.Prime 1198917409 := 
  lucas 23 [2, 2, 2, 2, 2, 3, 13, 41, 23431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr41, pr23431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr12073447 : Nat.Prime 12073447 := 
  lucas 5 [2, 3, 3, 7, 11, 31, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr31, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1207344701 : Nat.Prime 1207344701 := 
  lucas 2 [2, 2, 5, 5, 12073447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr12073447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447506580692799741 : Extra.Classified 1447506580692799741 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1198917409, 1207344701] ⟨pr1198917409, pr1207344701, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr34456931 : Nat.Prime 34456931 := 
  lucas 6 [2, 5, 29, 131, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr131, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68913863 : Nat.Prime 68913863 := 
  lucas 5 [2, 34456931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr34456931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr4488373 : Nat.Prime 4488373 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 1979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr1979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr700186189 : Nat.Prime 700186189 := 
  lucas 6 [2, 2, 3, 13, 4488373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr4488373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7001861891 : Nat.Prime 7001861891 := 
  lucas 6 [2, 5, 700186189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr700186189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447576053303884807 : Extra.Classified 1447576053303884807 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 68913863, 7001861891] ⟨pr3, pr68913863, pr7001861891, trivial⟩ (by decide +kernel)⟩
theorem pr9643 : Nat.Prime 9643 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr43943 : Nat.Prime 43943 := 
  lucas 5 [2, 127, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87887 : Nat.Prime 87887 := 
  lucas 5 [2, 43943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr3312109483 : Nat.Prime 3312109483 := 
  lucas 11 [2, 3, 11, 571, 87887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr571, pr87887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127754686978277 : Nat.Prime 127754686978277 := 
  lucas 2 [2, 2, 9643, 3312109483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9643, pr3312109483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447843867524817337 : Extra.Classified 1447843867524817337 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 1619, 127754686978277] ⟨pr7, pr1619, pr127754686978277, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr7237 : Nat.Prime 7237 := by norm_num
theorem pr607909 : Nat.Prime 607909 := 
  lucas 2 [2, 2, 3, 7, 7237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13373999 : Nat.Prime 13373999 := 
  lucas 7 [2, 11, 607909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr607909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41486144898001 : Nat.Prime 41486144898001 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 5, 5, 11, 47, 13373999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr11, pr47, pr13373999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5227254257148127 : Nat.Prime 5227254257148127 := 
  lucas 5 [2, 3, 3, 7, 41486144898001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr41486144898001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1447949429230031183 : Extra.Classified 1447949429230031183 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [277, 5227254257148127] ⟨pr277, pr5227254257148127, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr42697 : Nat.Prime 42697 := 
  lucas 5 [2, 2, 2, 3, 3, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6823 : Nat.Prime 6823 := by norm_num
theorem pr40939 : Nat.Prime 40939 := 
  lucas 2 [2, 3, 6823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr37123 : Nat.Prime 37123 := 
  lucas 3 [2, 3, 23, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr445477 : Nat.Prime 445477 := 
  lucas 2 [2, 2, 3, 37123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4454771 : Nat.Prime 4454771 := 
  lucas 14 [2, 5, 445477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr445477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr482782661816116367 : Nat.Prime 482782661816116367 := 
  lucas 5 [2, 31, 40939, 42697, 4454771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr40939, pr42697, pr4454771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1448347985448349133 : Extra.Classified 1448347985448349133 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 482782661816116367] ⟨pr3, pr482782661816116367, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr35509 : Nat.Prime 35509 := 
  lucas 2 [2, 2, 3, 11, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23435941 : Nat.Prime 23435941 := 
  lucas 6 [2, 2, 3, 5, 11, 35509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr35509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63558271993 : Nat.Prime 63558271993 := 
  lucas 5 [2, 2, 2, 3, 113, 23435941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr113, pr23435941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3821504661851119 : Nat.Prime 3821504661851119 := 
  lucas 21 [2, 3, 11, 911, 63558271993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr911, pr63558271993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1448350266841574357 : Extra.Classified 1448350266841574357 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [379, 3821504661851119] ⟨pr379, pr3821504661851119, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr31667 : Nat.Prime 31667 := 
  lucas 2 [2, 71, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32870347 : Nat.Prime 32870347 := 
  lucas 3 [2, 3, 173, 31667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr173, pr31667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr285283 : Nat.Prime 285283 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7727 : Nat.Prime 7727 := by norm_num
theorem pr44087634821 : Nat.Prime 44087634821 := 
  lucas 2 [2, 2, 5, 7727, 285283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7727, pr285283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1449175854975553399 : Extra.Classified 1449175854975553399 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [32870347, 44087634821] ⟨pr32870347, pr44087634821, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr13582273 : Nat.Prime 13582273 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 11, 59, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr59, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28278292387 : Nat.Prime 28278292387 := 
  lucas 3 [2, 3, 347, 13582273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr347, pr13582273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7212661256228221 : Nat.Prime 7212661256228221 := 
  lucas 7 [2, 2, 3, 3, 5, 13, 109, 28278292387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr109, pr28278292387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1449744912501876517 : Extra.Classified 1449744912501876517 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 67, 7212661256228221] ⟨pr3, pr67, pr7212661256228221, trivial⟩ (by decide +kernel)⟩
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr169063 : Nat.Prime 169063 := 
  lucas 3 [2, 3, 19, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr71713 : Nat.Prime 71713 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137688961 : Nat.Prime 137688961 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 71713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr71713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr826133767 : Nat.Prime 826133767 := 
  lucas 3 [2, 3, 137688961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr137688961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1450179624621483967 : Extra.Classified 1450179624621483967 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 3461, 169063, 826133767] ⟨pr3, pr3461, pr169063, pr826133767, trivial⟩ (by decide +kernel)⟩
theorem pr7243 : Nat.Prime 7243 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1655509 : Nat.Prime 1655509 := 
  lucas 2 [2, 2, 3, 19, 53, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr53, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80669 : Nat.Prime 80669 := 
  lucas 2 [2, 2, 7, 43, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr43, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr290187004421580901 : Nat.Prime 290187004421580901 := 
  lucas 2 [2, 2, 3, 5, 5, 7243, 80669, 1655509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr7243, pr80669, pr1655509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1450935022107906553 : Extra.Classified 1450935022107906553 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 290187004421580901] ⟨pr5, pr290187004421580901, trivial⟩ (by decide +kernel)⟩
theorem pr5867 : Nat.Prime 5867 := by norm_num
theorem pr16657 : Nat.Prime 16657 := 
  lucas 5 [2, 2, 2, 2, 3, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8161931 : Nat.Prime 8161931 := 
  lucas 17 [2, 5, 7, 7, 16657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr16657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr81517 : Nat.Prime 81517 := 
  lucas 2 [2, 2, 3, 6793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr484037356774427117 : Nat.Prime 484037356774427117 := 
  lucas 2 [2, 2, 31, 5867, 81517, 8161931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr5867, pr81517, pr8161931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1452112070323281383 : Extra.Classified 1452112070323281383 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 484037356774427117] ⟨pr3, pr484037356774427117, trivial⟩ (by decide +kernel)⟩
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr25933 : Nat.Prime 25933 := 
  lucas 2 [2, 2, 3, 2161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11801 : Nat.Prime 11801 := 
  lucas 3 [2, 2, 2, 5, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr306827 : Nat.Prime 306827 := 
  lucas 2 [2, 13, 11801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr11801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr421699 : Nat.Prime 421699 := 
  lucas 2 [2, 3, 67, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1452903604875687199 : Extra.Classified 1452903604875687199 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [433, 25933, 306827, 421699] ⟨pr433, pr25933, pr306827, pr421699, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr22637 : Nat.Prime 22637 := 
  lucas 2 [2, 2, 5659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11046857 : Nat.Prime 11046857 := 
  lucas 3 [2, 2, 2, 61, 22637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr61, pr22637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42640868021 : Nat.Prime 42640868021 := 
  lucas 2 [2, 2, 5, 193, 11046857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr193, pr11046857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1454133210016695223 : Extra.Classified 1454133210016695223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 61, 307, 607, 42640868021] ⟨pr3, pr61, pr307, pr607, pr42640868021, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr546317 : Nat.Prime 546317 := 
  lucas 2 [2, 2, 61, 2239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr2239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15708799019 : Nat.Prime 15708799019 := 
  lucas 2 [2, 11, 1307, 546317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1307, pr546317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15641 : Nat.Prime 15641 := 
  lucas 3 [2, 2, 2, 5, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69287773778642479 : Nat.Prime 69287773778642479 := 
  lucas 6 [2, 3, 47, 15641, 15708799019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr15641, pr15708799019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1455043249351492571 : Extra.Classified 1455043249351492571 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 69287773778642479] ⟨pr3, pr7, pr69287773778642479, trivial⟩ (by decide +kernel)⟩
theorem pr2999 : Nat.Prime 2999 := by norm_num
theorem pr113963 : Nat.Prime 113963 := 
  lucas 2 [2, 19, 2999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr2999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr327979 : Nat.Prime 327979 := 
  lucas 2 [2, 3, 3, 7, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41602022034099649 : Nat.Prime 41602022034099649 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 11, 17, 31, 113963, 327979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr17, pr31, pr113963, pr327979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1456070771193495907 : Extra.Classified 1456070771193495907 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 41602022034099649] ⟨pr5, pr7, pr41602022034099649, trivial⟩ (by decide +kernel)⟩
theorem pr3533 : Nat.Prime 3533 := by norm_num
theorem pr42397 : Nat.Prime 42397 := 
  lucas 2 [2, 2, 3, 3533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26964493 : Nat.Prime 26964493 := 
  lucas 2 [2, 2, 3, 53, 42397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr53, pr42397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr533971 : Nat.Prime 533971 := 
  lucas 2 [2, 3, 3, 5, 17, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr453875351 : Nat.Prime 453875351 := 
  lucas 13 [2, 5, 5, 17, 533971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr533971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1456383728264533121 : Extra.Classified 1456383728264533121 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 17, 26964493, 453875351] ⟨pr7, pr17, pr26964493, pr453875351, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1443906790513729733, 1444013512910712823, 1444895790920968079, 1444939274839770209, 1445143711504671823, 1447262835930500089, 1447300206760415737, 1447342090712183423, 1447506580692799741, 1447576053303884807, 1447843867524817337, 1447949429230031183, 1448347985448349133, 1448350266841574357, 1449175854975553399, 1449744912501876517, 1450179624621483967, 1450935022107906553, 1452112070323281383, 1452903604875687199, 1454133210016695223, 1455043249351492571, 1456070771193495907, 1456383728264533121]
theorem checked : Safe Extra.Classified entries :=
  cons item1443906790513729733 (
  cons item1444013512910712823 (
  cons item1444895790920968079 (
  cons item1444939274839770209 (
  cons item1445143711504671823 (
  cons item1447262835930500089 (
  cons item1447300206760415737 (
  cons item1447342090712183423 (
  cons item1447506580692799741 (
  cons item1447576053303884807 (
  cons item1447843867524817337 (
  cons item1447949429230031183 (
  cons item1448347985448349133 (
  cons item1448350266841574357 (
  cons item1449175854975553399 (
  cons item1449744912501876517 (
  cons item1450179624621483967 (
  cons item1450935022107906553 (
  cons item1452112070323281383 (
  cons item1452903604875687199 (
  cons item1454133210016695223 (
  cons item1455043249351492571 (
  cons item1456070771193495907 (
  cons item1456383728264533121 (nil))))))))))))))))))))))))
end Sieve.Check15b84
