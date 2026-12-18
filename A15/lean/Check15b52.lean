import Extra
namespace Sieve.Check15b52
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr64231 : Nat.Prime 64231 := 
  lucas 12 [2, 3, 5, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr14029 : Nat.Prime 14029 := 
  lucas 6 [2, 2, 3, 7, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr308639 : Nat.Prime 308639 := 
  lucas 7 [2, 11, 14029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr14029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr815453 : Nat.Prime 815453 := 
  lucas 2 [2, 2, 11, 43, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr43, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item986107487728166753 : Extra.Classified 986107487728166753 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [61, 64231, 308639, 815453] ⟨pr61, pr64231, pr308639, pr815453, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr489545291 : Nat.Prime 489545291 := 
  lucas 2 [2, 5, 13, 1051, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr1051, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8811815239 : Nat.Prime 8811815239 := 
  lucas 3 [2, 3, 3, 489545291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr489545291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr328965629648637827 : Nat.Prime 328965629648637827 := 
  lucas 2 [2, 13, 37, 151, 257, 8811815239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr151, pr257, pr8811815239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item986896888945915529 : Extra.Classified 986896888945915529 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 328965629648637827] ⟨pr3, pr328965629648637827, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1308869 : Nat.Prime 1308869 := 
  lucas 2 [2, 2, 11, 151, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr151, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr904181 : Nat.Prime 904181 := 
  lucas 2 [2, 2, 5, 53, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr53, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4506594664748513 : Nat.Prime 4506594664748513 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 17, 904181, 1308869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr17, pr904181, pr1308869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item986944231579925371 : Extra.Classified 986944231579925371 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 73, 4506594664748513] ⟨pr3, pr73, pr4506594664748513, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr702983 : Nat.Prime 702983 := 
  lucas 5 [2, 7, 149, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr149, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr649380546251 : Nat.Prime 649380546251 := 
  lucas 2 [2, 5, 5, 5, 5, 739, 702983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr739, pr702983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr880560020716357 : Nat.Prime 880560020716357 := 
  lucas 5 [2, 2, 3, 113, 649380546251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr649380546251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item987107783223044389 : Extra.Classified 987107783223044389 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [19, 59, 880560020716357] ⟨pr19, pr59, pr880560020716357, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr51349 : Nat.Prime 51349 := 
  lucas 10 [2, 2, 3, 11, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr3270061 : Nat.Prime 3270061 := 
  lucas 2 [2, 2, 3, 3, 5, 37, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr37, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2014972347469 : Nat.Prime 2014972347469 := 
  lucas 6 [2, 2, 3, 51349, 3270061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr51349, pr3270061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11348324260945409 : Nat.Prime 11348324260945409 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 2014972347469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr2014972347469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item987304210702252631 : Extra.Classified 987304210702252631 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 29, 11348324260945409] ⟨pr3, pr29, pr11348324260945409, trivial⟩ (by decide +kernel)⟩
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr31337 : Nat.Prime 31337 := 
  lucas 3 [2, 2, 2, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr30647587 : Nat.Prime 30647587 := 
  lucas 2 [2, 3, 163, 31337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr163, pr31337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr3437923719313 : Nat.Prime 3437923719313 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 19, 41, 30647587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr41, pr30647587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr987832373965081543 : Nat.Prime 987832373965081543 := 
  lucas 3 [2, 3, 3, 3, 17, 313, 3437923719313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr313, pr3437923719313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item987832373965085639 : Extra.Classified 987832373965085639 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [987832373965081543] ⟨pr987832373965081543, trivial⟩ (by decide +kernel)⟩
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr29251 : Nat.Prime 29251 := 
  lucas 2 [2, 3, 3, 5, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7312751 : Nat.Prime 7312751 := 
  lucas 17 [2, 5, 5, 5, 29251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr29251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr804402611 : Nat.Prime 804402611 := 
  lucas 2 [2, 5, 11, 7312751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr7312751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1608805223 : Nat.Prime 1608805223 := 
  lucas 5 [2, 804402611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr804402611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item988351767760535039 : Extra.Classified 988351767760535039 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 13, 2347, 4027, 1608805223] ⟨pr5, pr13, pr2347, pr4027, pr1608805223, trivial⟩ (by decide +kernel)⟩
theorem pr9337 : Nat.Prime 9337 := by norm_num
theorem pr168067 : Nat.Prime 168067 := 
  lucas 3 [2, 3, 3, 9337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr9337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr392651142661 : Nat.Prime 392651142661 := 
  lucas 10 [2, 2, 3, 3, 5, 7, 487, 577, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr487, pr577, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item989875493904094337 : Extra.Classified 989875493904094337 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 168067, 392651142661] ⟨pr3, pr5, pr168067, pr392651142661, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr3967 : Nat.Prime 3967 := by norm_num
theorem pr63473 : Nat.Prime 63473 := 
  lucas 3 [2, 2, 2, 2, 3967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr38951989 : Nat.Prime 38951989 := 
  lucas 2 [2, 2, 3, 29, 173, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr173, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr459866325190243 : Nat.Prime 459866325190243 := 
  lucas 3 [2, 3, 31, 63473, 38951989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr63473, pr38951989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item991931663435354167 : Extra.Classified 991931663435354167 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 719, 459866325190243] ⟨pr3, pr719, pr459866325190243, trivial⟩ (by decide +kernel)⟩
theorem pr9181 : Nat.Prime 9181 := by norm_num
theorem pr87697 : Nat.Prime 87697 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 3, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350789 : Nat.Prime 350789 := 
  lucas 2 [2, 2, 87697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr87697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701579 : Nat.Prime 701579 := 
  lucas 2 [2, 350789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr350789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr10211 : Nat.Prime 10211 := 
  lucas 6 [2, 5, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr19257947 : Nat.Prime 19257947 := 
  lucas 2 [2, 23, 41, 10211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr41, pr10211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr154063577 : Nat.Prime 154063577 := 
  lucas 3 [2, 2, 2, 19257947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19257947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item992353819014890039 : Extra.Classified 992353819014890039 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [9181, 701579, 154063577] ⟨pr9181, pr701579, pr154063577, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr11004881 : Nat.Prime 11004881 := 
  lucas 3 [2, 2, 2, 2, 5, 151, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr151, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr4493743958352667 : Nat.Prime 4493743958352667 := 
  lucas 2 [2, 3, 17, 43, 157, 593, 11004881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr43, pr157, pr593, pr11004881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item993117414795947599 : Extra.Classified 993117414795947599 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 17, 4493743958352667] ⟨pr13, pr17, pr4493743958352667, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr10008371 : Nat.Prime 10008371 := 
  lucas 2 [2, 5, 397, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr397, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20016743 : Nat.Prime 20016743 := 
  lucas 5 [2, 10008371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10008371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr7537 : Nat.Prime 7537 := by norm_num
theorem pr50015533 : Nat.Prime 50015533 := 
  lucas 6 [2, 2, 3, 7, 79, 7537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr79, pr7537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item994140033578536891 : Extra.Classified 994140033578536891 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 331, 20016743, 50015533] ⟨pr3, pr331, pr20016743, pr50015533, trivial⟩ (by decide +kernel)⟩
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr8602512166051 : Nat.Prime 8602512166051 := 
  lucas 10 [2, 3, 5, 5, 11, 59, 173, 353, 1447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr59, pr173, pr353, pr1447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item994579444078002749 : Extra.Classified 994579444078002749 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 19, 1217, 8602512166051] ⟨pr5, pr19, pr1217, pr8602512166051, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr7958011 : Nat.Prime 7958011 := 
  lucas 17 [2, 3, 5, 31, 43, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr43, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4236482378006687 : Nat.Prime 4236482378006687 := 
  lucas 5 [2, 19, 19, 19, 151, 257, 7958011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr19, pr151, pr257, pr7958011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item995573358831571573 : Extra.Classified 995573358831571573 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 47, 4236482378006687] ⟨pr5, pr47, pr4236482378006687, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr18859 : Nat.Prime 18859 := 
  lucas 2 [2, 3, 7, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4931 : Nat.Prime 4931 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr34283 : Nat.Prime 34283 := 
  lucas 2 [2, 61, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr52821198333581 : Nat.Prime 52821198333581 := 
  lucas 2 [2, 2, 5, 17, 919, 4931, 34283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr919, pr4931, pr34283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item996154979373004207 : Extra.Classified 996154979373004207 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [18859, 52821198333581] ⟨pr18859, pr52821198333581, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr5261 : Nat.Prime 5261 := by norm_num
theorem pr157831 : Nat.Prime 157831 := 
  lucas 15 [2, 3, 5, 5261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50177 : Nat.Prime 50177 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613062587 : Nat.Prime 613062587 := 
  lucas 2 [2, 41, 149, 50177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr149, pr50177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23296378307 : Nat.Prime 23296378307 := 
  lucas 2 [2, 19, 613062587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr613062587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item996437375519043739 : Extra.Classified 996437375519043739 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [271, 157831, 23296378307] ⟨pr271, pr157831, pr23296378307, trivial⟩ (by decide +kernel)⟩
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr12713 : Nat.Prime 12713 := 
  lucas 3 [2, 2, 2, 7, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr333636997159 : Nat.Prime 333636997159 := 
  lucas 3 [2, 3, 3, 47, 67, 463, 12713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr67, pr463, pr12713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item996762215417329883 : Extra.Classified 996762215417329883 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 37, 769, 333636997159] ⟨pr3, pr5, pr7, pr37, pr769, pr333636997159, trivial⟩ (by decide +kernel)⟩
theorem pr62423 : Nat.Prime 62423 := 
  lucas 5 [2, 23, 23, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr23, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29338811 : Nat.Prime 29338811 := 
  lucas 2 [2, 5, 47, 62423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr62423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176032867 : Nat.Prime 176032867 := 
  lucas 2 [2, 3, 29338811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29338811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142406491005790507 : Nat.Prime 142406491005790507 := 
  lucas 2 [2, 3, 3, 11, 11, 19, 113, 173, 176032867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr11, pr19, pr113, pr173, pr176032867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item996845437040549933 : Extra.Classified 996845437040549933 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 142406491005790507] ⟨pr7, pr142406491005790507, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr4673 : Nat.Prime 4673 := by norm_num
theorem pr476647 : Nat.Prime 476647 := 
  lucas 13 [2, 3, 17, 4673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr4673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr495667 : Nat.Prime 495667 := 
  lucas 5 [2, 3, 3, 3, 67, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr67, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997053027183473017 : Nat.Prime 997053027183473017 := 
  lucas 11 [2, 2, 2, 3, 101, 1741, 476647, 495667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr101, pr1741, pr476647, pr495667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item997053027183473033 : Extra.Classified 997053027183473033 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [997053027183473017] ⟨pr997053027183473017, trivial⟩ (by decide +kernel)⟩
theorem pr22091 : Nat.Prime 22091 := 
  lucas 2 [2, 5, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8350399 : Nat.Prime 8350399 := 
  lucas 3 [2, 3, 3, 3, 7, 22091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr22091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33401597 : Nat.Prime 33401597 := 
  lucas 2 [2, 2, 8350399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8350399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr254519 : Nat.Prime 254519 := 
  lucas 11 [2, 11, 23, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29870349841 : Nat.Prime 29870349841 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 5, 163, 254519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr163, pr254519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item997717387638096589 : Extra.Classified 997717387638096589 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [33401597, 29870349841] ⟨pr33401597, pr29870349841, trivial⟩ (by decide +kernel)⟩
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr19139 : Nat.Prime 19139 := 
  lucas 2 [2, 7, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr48821 : Nat.Prime 48821 := 
  lucas 2 [2, 2, 5, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7561396481 : Nat.Prime 7561396481 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11, 11, 48821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr11, pr11, pr48821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item997827626187794189 : Extra.Classified 997827626187794189 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 197, 19139, 7561396481] ⟨pr5, pr7, pr197, pr19139, pr7561396481, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr41999 : Nat.Prime 41999 := 
  lucas 11 [2, 11, 23, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1007977 : Nat.Prime 1007977 := 
  lucas 7 [2, 2, 2, 3, 41999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6229 : Nat.Prime 6229 := by norm_num
theorem pr753442647961 : Nat.Prime 753442647961 := 
  lucas 17 [2, 2, 2, 3, 5, 6229, 1007977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr6229, pr1007977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57261641245037 : Nat.Prime 57261641245037 := 
  lucas 2 [2, 2, 19, 753442647961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr753442647961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item998356715107220099 : Extra.Classified 998356715107220099 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 11, 317, 57261641245037] ⟨pr5, pr11, pr317, pr57261641245037, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr6581 : Nat.Prime 6581 := by norm_num
theorem pr13163 : Nat.Prime 13163 := 
  lucas 2 [2, 6581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr23593 : Nat.Prime 23593 := 
  lucas 5 [2, 2, 2, 3, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr7300853851 : Nat.Prime 7300853851 := 
  lucas 2 [2, 3, 5, 5, 2063, 23593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr2063, pr23593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr576606835444279 : Nat.Prime 576606835444279 := 
  lucas 6 [2, 3, 13163, 7300853851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13163, pr7300853851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1000412859495824129 : Extra.Classified 1000412859495824129 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 347, 576606835444279] ⟨pr5, pr347, pr576606835444279, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr470521 : Nat.Prime 470521 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr12431117 : Nat.Prime 12431117 := 
  lucas 2 [2, 2, 1289, 2411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1289, pr2411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125255934893 : Nat.Prime 125255934893 := 
  lucas 2 [2, 2, 11, 229, 12431117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr229, pr12431117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1001904311610417317 : Extra.Classified 1001904311610417317 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 470521, 125255934893] ⟨pr17, pr470521, pr125255934893, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [986107487728166753, 986896888945915529, 986944231579925371, 987107783223044389, 987304210702252631, 987832373965085639, 988351767760535039, 989875493904094337, 991931663435354167, 992353819014890039, 993117414795947599, 994140033578536891, 994579444078002749, 995573358831571573, 996154979373004207, 996437375519043739, 996762215417329883, 996845437040549933, 997053027183473033, 997717387638096589, 997827626187794189, 998356715107220099, 1000412859495824129, 1001904311610417317]
theorem checked : Safe Extra.Classified entries :=
  cons item986107487728166753 (
  cons item986896888945915529 (
  cons item986944231579925371 (
  cons item987107783223044389 (
  cons item987304210702252631 (
  cons item987832373965085639 (
  cons item988351767760535039 (
  cons item989875493904094337 (
  cons item991931663435354167 (
  cons item992353819014890039 (
  cons item993117414795947599 (
  cons item994140033578536891 (
  cons item994579444078002749 (
  cons item995573358831571573 (
  cons item996154979373004207 (
  cons item996437375519043739 (
  cons item996762215417329883 (
  cons item996845437040549933 (
  cons item997053027183473033 (
  cons item997717387638096589 (
  cons item997827626187794189 (
  cons item998356715107220099 (
  cons item1000412859495824129 (
  cons item1001904311610417317 (nil))))))))))))))))))))))))
end Sieve.Check15b52
