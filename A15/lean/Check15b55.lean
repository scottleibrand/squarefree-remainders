import Extra
namespace Sieve.Check15b55
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr21841 : Nat.Prime 21841 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr236729 : Nat.Prime 236729 := 
  lucas 3 [2, 2, 2, 127, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr127, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9587997959 : Nat.Prime 9587997959 := 
  lucas 7 [2, 7, 11, 263, 236729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr263, pr236729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1033445571990131297 : Extra.Classified 1033445571990131297 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 7, 47, 21841, 9587997959] ⟨pr3, pr5, pr7, pr47, pr21841, pr9587997959, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr24281 : Nat.Prime 24281 := 
  lucas 3 [2, 2, 2, 5, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48563 : Nat.Prime 48563 := 
  lucas 2 [2, 24281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr24281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97127 : Nat.Prime 97127 := 
  lucas 5 [2, 48563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr48563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16317337 : Nat.Prime 16317337 := 
  lucas 10 [2, 2, 2, 3, 7, 97127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr97127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1076944243 : Nat.Prime 1076944243 := 
  lucas 7 [2, 3, 11, 16317337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr16317337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr7687 : Nat.Prime 7687 := by norm_num
theorem pr814823 : Nat.Prime 814823 := 
  lucas 5 [2, 53, 7687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr7687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33345719678731583 : Nat.Prime 33345719678731583 := 
  lucas 5 [2, 19, 814823, 1076944243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr814823, pr1076944243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1033717310040681121 : Extra.Classified 1033717310040681121 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 33345719678731583] ⟨pr31, pr33345719678731583, trivial⟩ (by decide +kernel)⟩
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr13667369 : Nat.Prime 13667369 := 
  lucas 3 [2, 2, 2, 11, 13, 13, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr13, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr2796139 : Nat.Prime 2796139 := 
  lucas 2 [2, 3, 3, 31, 5011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr5011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229283399 : Nat.Prime 229283399 := 
  lucas 7 [2, 41, 2796139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr2796139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25221173891 : Nat.Prime 25221173891 := 
  lucas 10 [2, 5, 11, 229283399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr229283399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1034121270544388849 : Extra.Classified 1034121270544388849 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 13667369, 25221173891] ⟨pr3, pr13667369, pr25221173891, trivial⟩ (by decide +kernel)⟩
theorem pr2467 : Nat.Prime 2467 := by norm_num
theorem pr7529 : Nat.Prime 7529 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr28493 : Nat.Prime 28493 := 
  lucas 2 [2, 2, 17, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr651841 : Nat.Prime 651841 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 5, 7, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1034921842472410589 : Extra.Classified 1034921842472410589 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 2467, 7529, 28493, 651841] ⟨pr3, pr2467, pr7529, pr28493, pr651841, trivial⟩ (by decide +kernel)⟩
theorem pr63601 : Nat.Prime 63601 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr483061 : Nat.Prime 483061 := 
  lucas 2 [2, 2, 3, 5, 83, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr83, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8537 : Nat.Prime 8537 := by norm_num
theorem pr1604957 : Nat.Prime 1604957 := 
  lucas 2 [2, 2, 47, 8537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr8537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1035496454473122149 : Extra.Classified 1035496454473122149 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 63601, 483061, 1604957] ⟨pr3, pr7, pr63601, pr483061, pr1604957, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr6719 : Nat.Prime 6719 := by norm_num
theorem pr14593669 : Nat.Prime 14593669 := 
  lucas 2 [2, 2, 3, 181, 6719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr181, pr6719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145936691 : Nat.Prime 145936691 := 
  lucas 2 [2, 5, 14593669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr14593669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr1389173 : Nat.Prime 1389173 := 
  lucas 2 [2, 2, 17, 31, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr31, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202819259 : Nat.Prime 202819259 := 
  lucas 2 [2, 73, 1389173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr1389173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1035957003533627107 : Extra.Classified 1035957003533627107 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 145936691, 202819259] ⟨pr5, pr7, pr145936691, pr202819259, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr33862993 : Nat.Prime 33862993 := 
  lucas 7 [2, 2, 2, 2, 3, 23, 37, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr37, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr8709674969722607 : Nat.Prime 8709674969722607 := 
  lucas 5 [2, 11, 19, 23, 31, 863, 33862993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr23, pr31, pr863, pr33862993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1036451321396990237 : Extra.Classified 1036451321396990237 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 17, 8709674969722607] ⟨pr7, pr17, pr8709674969722607, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr6959 : Nat.Prime 6959 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr21937 : Nat.Prime 21937 := 
  lucas 7 [2, 2, 2, 2, 3, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr17580431153820499 : Nat.Prime 17580431153820499 := 
  lucas 2 [2, 3, 71, 83, 3257, 6959, 21937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr83, pr3257, pr6959, pr21937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1037245438075411489 : Extra.Classified 1037245438075411489 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [59, 17580431153820499] ⟨pr59, pr17580431153820499, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr82009 : Nat.Prime 82009 := 
  lucas 13 [2, 2, 2, 3, 3, 17, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr17, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr328037 : Nat.Prime 328037 := 
  lucas 2 [2, 2, 82009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr82009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr17212649 : Nat.Prime 17212649 := 
  lucas 3 [2, 2, 2, 23, 139, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr139, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1038500204460419191 : Extra.Classified 1038500204460419191 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [17, 31, 349, 328037, 17212649] ⟨pr17, pr31, pr349, pr328037, pr17212649, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr13097153 : Nat.Prime 13097153 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 113, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr113, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26194307 : Nat.Prime 26194307 := 
  lucas 2 [2, 13097153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13097153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1038553412766728071 : Extra.Classified 1038553412766728071 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 37, 241, 461, 643, 26194307] ⟨pr3, pr5, pr37, pr241, pr461, pr643, pr26194307, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr19819 : Nat.Prime 19819 := 
  lucas 3 [2, 3, 3, 3, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8461 : Nat.Prime 8461 := by norm_num
theorem pr50767 : Nat.Prime 50767 := 
  lucas 5 [2, 3, 8461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7937 : Nat.Prime 7937 := by norm_num
theorem pr7229 : Nat.Prime 7229 := by norm_num
theorem pr344259439 : Nat.Prime 344259439 := 
  lucas 3 [2, 3, 7229, 7937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7229, pr7937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1039131115098515849 : Extra.Classified 1039131115098515849 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 19819, 50767, 344259439] ⟨pr3, pr19819, pr50767, pr344259439, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr13003 : Nat.Prime 13003 := 
  lucas 5 [2, 3, 11, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2273 : Nat.Prime 2273 := by norm_num
theorem pr545521 : Nat.Prime 545521 := 
  lucas 23 [2, 2, 2, 2, 3, 5, 2273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr2273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr668939 : Nat.Prime 668939 := 
  lucas 2 [2, 193, 1733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr193, pr1733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1039167767626340899 : Extra.Classified 1039167767626340899 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 73, 13003, 545521, 668939] ⟨pr3, pr73, pr13003, pr545521, pr668939, trivial⟩ (by decide +kernel)⟩
theorem pr76001 : Nat.Prime 76001 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr13963 : Nat.Prime 13963 := 
  lucas 3 [2, 3, 13, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr558521 : Nat.Prime 558521 := 
  lucas 3 [2, 2, 2, 5, 13963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1953794704319 : Nat.Prime 1953794704319 := 
  lucas 19 [2, 17, 137, 751, 558521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr137, pr751, pr558521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1039432459260642329 : Extra.Classified 1039432459260642329 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 76001, 1953794704319] ⟨pr7, pr76001, pr1953794704319, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr411113 : Nat.Prime 411113 := 
  lucas 3 [2, 2, 2, 13, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr706001 : Nat.Prime 706001 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 5, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr5, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr1151116386022159 : Nat.Prime 1151116386022159 := 
  lucas 15 [2, 3, 661, 411113, 706001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr661, pr411113, pr706001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1039458096578010089 : Extra.Classified 1039458096578010089 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 43, 1151116386022159] ⟨pr3, pr7, pr43, pr1151116386022159, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr140593 : Nat.Prime 140593 := 
  lucas 7 [2, 2, 2, 2, 3, 29, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr29, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5061349 : Nat.Prime 5061349 := 
  lucas 2 [2, 2, 3, 3, 140593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr140593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2344301 : Nat.Prime 2344301 := 
  lucas 3 [2, 2, 5, 5, 7, 17, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr17, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75017633 : Nat.Prime 75017633 := 
  lucas 3 [2, 2, 2, 2, 2, 2344301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2344301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1500352661 : Nat.Prime 1500352661 := 
  lucas 2 [2, 2, 5, 75017633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr75017633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1040351756334757409 : Extra.Classified 1040351756334757409 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [137, 5061349, 1500352661] ⟨pr137, pr5061349, pr1500352661, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr25955297 : Nat.Prime 25955297 := 
  lucas 3 [2, 2, 2, 2, 2, 41, 73, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr41, pr73, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr1042093621483931143 : Nat.Prime 1042093621483931143 := 
  lucas 5 [2, 3, 3, 7, 251, 701, 1811, 25955297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr251, pr701, pr1811, pr25955297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1042093621483931207 : Extra.Classified 1042093621483931207 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1042093621483931143] ⟨pr1042093621483931143, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr112078847 : Nat.Prime 112078847 := 
  lucas 10 [2, 11, 37, 157, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr37, pr157, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9941 : Nat.Prime 9941 := by norm_num
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr443229427 : Nat.Prime 443229427 := 
  lucas 2 [2, 3, 3, 2477, 9941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2477, pr9941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1043209505827245073 : Extra.Classified 1043209505827245073 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 112078847, 443229427] ⟨pr3, pr7, pr112078847, pr443229427, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr19687 : Nat.Prime 19687 := 
  lucas 5 [2, 3, 17, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249788657 : Nat.Prime 249788657 := 
  lucas 3 [2, 2, 2, 2, 13, 61, 19687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr61, pr19687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16061 : Nat.Prime 16061 := 
  lucas 12 [2, 2, 5, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3731025726671611 : Nat.Prime 3731025726671611 := 
  lucas 2 [2, 3, 5, 31, 16061, 249788657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr16061, pr249788657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1044687203468051081 : Nat.Prime 1044687203468051081 := 
  lucas 12 [2, 2, 2, 5, 7, 3731025726671611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr3731025726671611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1044687203468051089 : Extra.Classified 1044687203468051089 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [1044687203468051081] ⟨pr1044687203468051081, trivial⟩ (by decide +kernel)⟩
theorem pr42331 : Nat.Prime 42331 := 
  lucas 3 [2, 3, 5, 17, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109297 : Nat.Prime 109297 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr135617 : Nat.Prime 135617 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr207515437487 : Nat.Prime 207515437487 := 
  lucas 5 [2, 7, 109297, 135617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr109297, pr135617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1045335982127205539 : Extra.Classified 1045335982127205539 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 17, 42331, 207515437487] ⟨pr7, pr17, pr42331, pr207515437487, trivial⟩ (by decide +kernel)⟩
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr21851 : Nat.Prime 21851 := 
  lucas 6 [2, 5, 5, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr121316753 : Nat.Prime 121316753 := 
  lucas 3 [2, 2, 2, 2, 347, 21851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr347, pr21851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1045477049154949399 : Extra.Classified 1045477049154949399 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 47, 2179, 4007, 121316753] ⟨pr3, pr7, pr47, pr2179, pr4007, pr121316753, trivial⟩ (by decide +kernel)⟩
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr117119 : Nat.Prime 117119 := 
  lucas 7 [2, 31, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234239 : Nat.Prime 234239 := 
  lucas 11 [2, 117119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr117119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr897163 : Nat.Prime 897163 := 
  lucas 2 [2, 3, 7, 41, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr41, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3769 : Nat.Prime 3769 := by norm_num
theorem pr15077 : Nat.Prime 15077 := 
  lucas 2 [2, 2, 3769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1658471 : Nat.Prime 1658471 := 
  lucas 11 [2, 5, 11, 15077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr15077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1045585847868993337 : Extra.Classified 1045585847868993337 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 234239, 897163, 1658471] ⟨pr3, pr234239, pr897163, pr1658471, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr10009 : Nat.Prime 10009 := 
  lucas 11 [2, 2, 2, 3, 3, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr528166979691157 : Nat.Prime 528166979691157 := 
  lucas 2 [2, 2, 3, 3, 13, 131, 491, 1753, 10009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr131, pr491, pr1753, pr10009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1046298786768182081 : Extra.Classified 1046298786768182081 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 283, 528166979691157] ⟨pr7, pr283, pr528166979691157, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr1332803 : Nat.Prime 1332803 := 
  lucas 2 [2, 257, 2593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr257, pr2593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3277117 : Nat.Prime 3277117 := 
  lucas 5 [2, 2, 3, 3, 29, 43, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr43, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8735502737903 : Nat.Prime 8735502737903 := 
  lucas 5 [2, 1332803, 3277117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1332803, pr3277117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1046644260541847977 : Extra.Classified 1046644260541847977 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 31, 773, 8735502737903] ⟨pr5, pr31, pr773, pr8735502737903, trivial⟩ (by decide +kernel)⟩
theorem pr4229 : Nat.Prime 4229 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr175349 : Nat.Prime 175349 := 
  lucas 2 [2, 2, 59, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350699 : Nat.Prime 350699 := 
  lucas 2 [2, 175349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr175349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr25541 : Nat.Prime 25541 := 
  lucas 2 [2, 2, 5, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13843223 : Nat.Prime 13843223 := 
  lucas 5 [2, 271, 25541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr271, pr25541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1047079371748848491 : Extra.Classified 1047079371748848491 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 4229, 350699, 13843223] ⟨pr3, pr17, pr4229, pr350699, pr13843223, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1033445571990131297, 1033717310040681121, 1034121270544388849, 1034921842472410589, 1035496454473122149, 1035957003533627107, 1036451321396990237, 1037245438075411489, 1038500204460419191, 1038553412766728071, 1039131115098515849, 1039167767626340899, 1039432459260642329, 1039458096578010089, 1040351756334757409, 1042093621483931207, 1043209505827245073, 1044687203468051089, 1045335982127205539, 1045477049154949399, 1045585847868993337, 1046298786768182081, 1046644260541847977, 1047079371748848491]
theorem checked : Safe Extra.Classified entries :=
  cons item1033445571990131297 (
  cons item1033717310040681121 (
  cons item1034121270544388849 (
  cons item1034921842472410589 (
  cons item1035496454473122149 (
  cons item1035957003533627107 (
  cons item1036451321396990237 (
  cons item1037245438075411489 (
  cons item1038500204460419191 (
  cons item1038553412766728071 (
  cons item1039131115098515849 (
  cons item1039167767626340899 (
  cons item1039432459260642329 (
  cons item1039458096578010089 (
  cons item1040351756334757409 (
  cons item1042093621483931207 (
  cons item1043209505827245073 (
  cons item1044687203468051089 (
  cons item1045335982127205539 (
  cons item1045477049154949399 (
  cons item1045585847868993337 (
  cons item1046298786768182081 (
  cons item1046644260541847977 (
  cons item1047079371748848491 (nil))))))))))))))))))))))))
end Sieve.Check15b55
