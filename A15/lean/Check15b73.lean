import Extra
namespace Sieve.Check15b73
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr337320223 : Nat.Prime 337320223 := 
  lucas 6 [2, 3, 17, 17, 47, 4139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr47, pr4139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3853 : Nat.Prime 3853 := by norm_num
theorem pr15413 : Nat.Prime 15413 := 
  lucas 2 [2, 2, 3853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr9511 : Nat.Prime 9511 := by norm_num
theorem pr3811419119 : Nat.Prime 3811419119 := 
  lucas 7 [2, 13, 9511, 15413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr9511, pr15413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1285668747167544049 : Extra.Classified 1285668747167544049 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [337320223, 3811419119] ⟨pr337320223, pr3811419119, trivial⟩ (by decide +kernel)⟩
theorem pr4523 : Nat.Prime 4523 := by norm_num
theorem pr244243 : Nat.Prime 244243 := 
  lucas 2 [2, 3, 3, 3, 4523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr4523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr38921 : Nat.Prime 38921 := 
  lucas 6 [2, 2, 2, 5, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1478999 : Nat.Prime 1478999 := 
  lucas 11 [2, 19, 38921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr38921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5439758323 : Nat.Prime 5439758323 := 
  lucas 3 [2, 3, 613, 1478999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr613, pr1478999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21759033293 : Nat.Prime 21759033293 := 
  lucas 2 [2, 2, 5439758323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5439758323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1286106959596892159 : Nat.Prime 1286106959596892159 := 
  lucas 11 [2, 11, 11, 244243, 21759033293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr244243, pr21759033293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1286106959596892287 : Extra.Classified 1286106959596892287 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1286106959596892159] ⟨pr1286106959596892159, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr301619 : Nat.Prime 301619 := 
  lucas 2 [2, 239, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr409729 : Nat.Prime 409729 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 2, 3, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr203145277117 : Nat.Prime 203145277117 := 
  lucas 2 [2, 2, 3, 79, 523, 409729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr523, pr409729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1286721982113800899 : Extra.Classified 1286721982113800899 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 301619, 203145277117] ⟨pr3, pr7, pr301619, pr203145277117, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr42571 : Nat.Prime 42571 := 
  lucas 2 [2, 3, 3, 5, 11, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2979971 : Nat.Prime 2979971 := 
  lucas 2 [2, 5, 7, 42571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr42571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr151381 : Nat.Prime 151381 := 
  lucas 6 [2, 2, 3, 3, 5, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19679531 : Nat.Prime 19679531 := 
  lucas 6 [2, 5, 13, 151381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr151381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr143975448797 : Nat.Prime 143975448797 := 
  lucas 2 [2, 2, 31, 59, 19679531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr59, pr19679531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1287127986381138757 : Extra.Classified 1287127986381138757 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 2979971, 143975448797] ⟨pr3, pr2979971, pr143975448797, trivial⟩ (by decide +kernel)⟩
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr353237 : Nat.Prime 353237 := 
  lucas 2 [2, 2, 13, 6793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr6793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr61471 : Nat.Prime 61471 := 
  lucas 3 [2, 3, 3, 5, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41308513 : Nat.Prime 41308513 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 7, 61471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr61471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28255022893 : Nat.Prime 28255022893 := 
  lucas 5 [2, 2, 3, 3, 19, 41308513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr41308513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1287512818293450737 : Extra.Classified 1287512818293450737 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 43, 353237, 28255022893] ⟨pr3, pr43, pr353237, pr28255022893, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3407 : Nat.Prime 3407 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr45181 : Nat.Prime 45181 := 
  lucas 2 [2, 2, 3, 3, 5, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr115163 : Nat.Prime 115163 := 
  lucas 2 [2, 71, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38234117 : Nat.Prime 38234117 := 
  lucas 2 [2, 2, 83, 115163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr83, pr115163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1288911659172185549 : Extra.Classified 1288911659172185549 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 73, 3407, 45181, 38234117] ⟨pr3, pr73, pr3407, pr45181, pr38234117, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr23369 : Nat.Prime 23369 := 
  lucas 3 [2, 2, 2, 23, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr107857 : Nat.Prime 107857 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 7, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1933660297 : Nat.Prime 1933660297 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 83, 107857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr83, pr107857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1293407751217015487 : Extra.Classified 1293407751217015487 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 29, 47, 23369, 1933660297] ⟨pr3, pr7, pr29, pr47, pr23369, pr1933660297, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr327079 : Nat.Prime 327079 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr32377 : Nat.Prime 32377 := 
  lucas 5 [2, 2, 2, 3, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9886353925505311 : Nat.Prime 9886353925505311 := 
  lucas 12 [2, 3, 3, 5, 11, 23, 41, 32377, 327079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr23, pr41, pr32377, pr327079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1295112364241195749 : Extra.Classified 1295112364241195749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [131, 9886353925505311] ⟨pr131, pr9886353925505311, trivial⟩ (by decide +kernel)⟩
theorem pr27091 : Nat.Prime 27091 := 
  lucas 2 [2, 3, 3, 5, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr116089 : Nat.Prime 116089 := 
  lucas 11 [2, 2, 2, 3, 7, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6217 : Nat.Prime 6217 := by norm_num
theorem pr285983 : Nat.Prime 285983 := 
  lucas 5 [2, 23, 6217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr6217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8579491 : Nat.Prime 8579491 := 
  lucas 2 [2, 3, 5, 285983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr285983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137271857 : Nat.Prime 137271857 := 
  lucas 3 [2, 2, 2, 2, 8579491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8579491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1295146421650899553 : Extra.Classified 1295146421650899553 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 27091, 116089, 137271857] ⟨pr3, pr27091, pr116089, pr137271857, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr585841 : Nat.Prime 585841 := 
  lucas 19 [2, 2, 2, 2, 3, 5, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr15359 : Nat.Prime 15359 := 
  lucas 11 [2, 7, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86414806456151989 : Nat.Prime 86414806456151989 := 
  lucas 2 [2, 2, 3, 421, 1901, 15359, 585841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr421, pr1901, pr15359, pr585841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1296222096842281883 : Extra.Classified 1296222096842281883 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 86414806456151989] ⟨pr3, pr5, pr86414806456151989, trivial⟩ (by decide +kernel)⟩
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr170197 : Nat.Prime 170197 := 
  lucas 5 [2, 2, 3, 13, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4229 : Nat.Prime 4229 := by norm_num
theorem pr59207 : Nat.Prime 59207 := 
  lucas 5 [2, 7, 4229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120922245349 : Nat.Prime 120922245349 := 
  lucas 2 [2, 2, 3, 59207, 170197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59207, pr170197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr5976944743110373 : Nat.Prime 5976944743110373 := 
  lucas 2 [2, 2, 3, 3, 1373, 120922245349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1373, pr120922245349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1296997009254955037 : Extra.Classified 1296997009254955037 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 31, 5976944743110373] ⟨pr7, pr31, pr5976944743110373, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr12739 : Nat.Prime 12739 := 
  lucas 2 [2, 3, 11, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr1624141 : Nat.Prime 1624141 := 
  lucas 6 [2, 2, 3, 3, 5, 7, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337821329 : Nat.Prime 337821329 := 
  lucas 3 [2, 2, 2, 2, 13, 1624141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr1624141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47294986061 : Nat.Prime 47294986061 := 
  lucas 10 [2, 2, 5, 7, 337821329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr337821329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1298367733113975253 : Extra.Classified 1298367733113975253 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 431, 12739, 47294986061] ⟨pr5, pr431, pr12739, pr47294986061, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr7537 : Nat.Prime 7537 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr18979 : Nat.Prime 18979 := 
  lucas 2 [2, 3, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr39654079 : Nat.Prime 39654079 := 
  lucas 3 [2, 3, 29, 349, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr349, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1298958244919901857 : Extra.Classified 1298958244919901857 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [229, 7537, 18979, 39654079] ⟨pr229, pr7537, pr18979, pr39654079, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr95751577 : Nat.Prime 95751577 := 
  lucas 5 [2, 2, 2, 3, 3, 23, 67, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr23, pr67, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr371561 : Nat.Prime 371561 := 
  lucas 3 [2, 2, 2, 5, 7, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr1940291543 : Nat.Prime 1940291543 := 
  lucas 5 [2, 7, 373, 371561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr373, pr371561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1300501825574093689 : Extra.Classified 1300501825574093689 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 95751577, 1940291543] ⟨pr7, pr95751577, pr1940291543, trivial⟩ (by decide +kernel)⟩
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr3086423 : Nat.Prime 3086423 := 
  lucas 5 [2, 31, 67, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr67, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6172847 : Nat.Prime 6172847 := 
  lucas 5 [2, 3086423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3086423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7333 : Nat.Prime 7333 := by norm_num
theorem pr117329 : Nat.Prime 117329 := 
  lucas 3 [2, 2, 2, 2, 7333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234659 : Nat.Prime 234659 := 
  lucas 2 [2, 117329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr117329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3301 : Nat.Prime 3301 := by norm_num
theorem pr210693745649 : Nat.Prime 210693745649 := 
  lucas 3 [2, 2, 2, 2, 17, 3301, 234659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr3301, pr234659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1300580255748192959 : Extra.Classified 1300580255748192959 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [6172847, 210693745649] ⟨pr6172847, pr210693745649, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr109841 : Nat.Prime 109841 := 
  lucas 3 [2, 2, 2, 2, 5, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659047 : Nat.Prime 659047 := 
  lucas 5 [2, 3, 109841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8933 : Nat.Prime 8933 := by norm_num
theorem pr107197 : Nat.Prime 107197 := 
  lucas 2 [2, 2, 3, 8933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9325517686189 : Nat.Prime 9325517686189 := 
  lucas 2 [2, 2, 3, 11, 107197, 659047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr107197, pr659047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61996041577784473 : Nat.Prime 61996041577784473 := 
  lucas 5 [2, 2, 2, 3, 277, 9325517686189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr277, pr9325517686189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1301916873133473941 : Extra.Classified 1301916873133473941 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 61996041577784473] ⟨pr3, pr7, pr61996041577784473, trivial⟩ (by decide +kernel)⟩
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr18789467 : Nat.Prime 18789467 := 
  lucas 2 [2, 103, 197, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr197, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3188309497363 : Nat.Prime 3188309497363 := 
  lucas 2 [2, 3, 3, 11, 857, 18789467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr857, pr18789467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr62012619723710351 : Nat.Prime 62012619723710351 := 
  lucas 11 [2, 5, 5, 389, 3188309497363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr389, pr3188309497363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1302265014197917387 : Extra.Classified 1302265014197917387 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 62012619723710351] ⟨pr3, pr7, pr62012619723710351, trivial⟩ (by decide +kernel)⟩
theorem pr7187 : Nat.Prime 7187 := by norm_num
theorem pr474343 : Nat.Prime 474343 := 
  lucas 3 [2, 3, 11, 7187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr7187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3217 : Nat.Prime 3217 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr191413 : Nat.Prime 191413 := 
  lucas 2 [2, 2, 3, 3, 13, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1373179634831 : Nat.Prime 1373179634831 := 
  lucas 7 [2, 5, 223, 3217, 191413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr223, pr3217, pr191413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2746359269663 : Nat.Prime 2746359269663 := 
  lucas 5 [2, 1373179634831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1373179634831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1302716295049756441 : Extra.Classified 1302716295049756441 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [474343, 2746359269663] ⟨pr474343, pr2746359269663, trivial⟩ (by decide +kernel)⟩
theorem pr7549 : Nat.Prime 7549 := by norm_num
theorem pr187381279 : Nat.Prime 187381279 := 
  lucas 3 [2, 3, 3, 7, 197, 7549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr197, pr7549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1020853207993 : Nat.Prime 1020853207993 := 
  lucas 5 [2, 2, 2, 3, 227, 187381279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr227, pr187381279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12250238495917 : Nat.Prime 12250238495917 := 
  lucas 2 [2, 2, 3, 1020853207993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1020853207993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1303180371195650461 : Nat.Prime 1303180371195650461 := 
  lucas 7 [2, 2, 3, 3, 3, 5, 197, 12250238495917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr197, pr12250238495917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1303180371195654557 : Extra.Classified 1303180371195654557 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1303180371195650461] ⟨pr1303180371195650461, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr47533 : Nat.Prime 47533 := 
  lucas 2 [2, 2, 3, 17, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr285199 : Nat.Prime 285199 := 
  lucas 3 [2, 3, 47533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr7919 : Nat.Prime 7919 := by norm_num
theorem pr902767 : Nat.Prime 902767 := 
  lucas 3 [2, 3, 19, 7919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr7919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64363676033 : Nat.Prime 64363676033 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 557, 902767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr557, pr902767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1303308378906426281 : Extra.Classified 1303308378906426281 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [71, 285199, 64363676033] ⟨pr71, pr285199, pr64363676033, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr265249 : Nat.Prime 265249 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8419 : Nat.Prime 8419 := by norm_num
theorem pr404113 : Nat.Prime 404113 := 
  lucas 7 [2, 2, 2, 2, 3, 8419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr8419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1616453 : Nat.Prime 1616453 := 
  lucas 2 [2, 2, 404113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr404113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90521369 : Nat.Prime 90521369 := 
  lucas 3 [2, 2, 2, 7, 1616453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr1616453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7060666783 : Nat.Prime 7060666783 := 
  lucas 3 [2, 3, 13, 90521369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr90521369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1305365858056221383 : Extra.Classified 1305365858056221383 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [17, 41, 265249, 7060666783] ⟨pr17, pr41, pr265249, pr7060666783, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr219627619 : Nat.Prime 219627619 := 
  lucas 7 [2, 3, 7, 59, 263, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr59, pr263, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr146640529398683 : Nat.Prime 146640529398683 := 
  lucas 2 [2, 11, 11, 31, 89, 219627619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr31, pr89, pr219627619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1306420476412883231 : Extra.Classified 1306420476412883231 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [59, 151, 146640529398683] ⟨pr59, pr151, pr146640529398683, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr4463 : Nat.Prime 4463 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr3576761 : Nat.Prime 3576761 := 
  lucas 3 [2, 2, 2, 5, 11, 11, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr11, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1307061863557709071 : Extra.Classified 1307061863557709071 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [53, 709, 2179, 4463, 3576761] ⟨pr53, pr709, pr2179, pr4463, pr3576761, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr251443 : Nat.Prime 251443 := 
  lucas 2 [2, 3, 3, 61, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1162927 : Nat.Prime 1162927 := 
  lucas 3 [2, 3, 3, 23, 53, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr53, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11629271 : Nat.Prime 11629271 := 
  lucas 11 [2, 5, 1162927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1162927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9210382633 : Nat.Prime 9210382633 := 
  lucas 5 [2, 2, 2, 3, 3, 11, 11629271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr11629271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1308475725820021739 : Extra.Classified 1308475725820021739 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 113, 251443, 9210382633] ⟨pr5, pr113, pr251443, pr9210382633, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1285668747167544049, 1286106959596892287, 1286721982113800899, 1287127986381138757, 1287512818293450737, 1288911659172185549, 1293407751217015487, 1295112364241195749, 1295146421650899553, 1296222096842281883, 1296997009254955037, 1298367733113975253, 1298958244919901857, 1300501825574093689, 1300580255748192959, 1301916873133473941, 1302265014197917387, 1302716295049756441, 1303180371195654557, 1303308378906426281, 1305365858056221383, 1306420476412883231, 1307061863557709071, 1308475725820021739]
theorem checked : Safe Extra.Classified entries :=
  cons item1285668747167544049 (
  cons item1286106959596892287 (
  cons item1286721982113800899 (
  cons item1287127986381138757 (
  cons item1287512818293450737 (
  cons item1288911659172185549 (
  cons item1293407751217015487 (
  cons item1295112364241195749 (
  cons item1295146421650899553 (
  cons item1296222096842281883 (
  cons item1296997009254955037 (
  cons item1298367733113975253 (
  cons item1298958244919901857 (
  cons item1300501825574093689 (
  cons item1300580255748192959 (
  cons item1301916873133473941 (
  cons item1302265014197917387 (
  cons item1302716295049756441 (
  cons item1303180371195654557 (
  cons item1303308378906426281 (
  cons item1305365858056221383 (
  cons item1306420476412883231 (
  cons item1307061863557709071 (
  cons item1308475725820021739 (nil))))))))))))))))))))))))
end Sieve.Check15b73
