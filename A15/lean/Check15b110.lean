import Extra
namespace Sieve.Check15b110
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr236053 : Nat.Prime 236053 := 
  lucas 2 [2, 2, 3, 3, 79, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr79, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr284897 : Nat.Prime 284897 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1823669775321115829 : Extra.Classified 1823669775321115829 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [3, 7, 463, 2789, 236053, 284897] ⟨pr3, pr7, pr463, pr2789, pr236053, pr284897, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23563 : Nat.Prime 23563 := 
  lucas 2 [2, 3, 3, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2576425547 : Nat.Prime 2576425547 := 
  lucas 2 [2, 23, 2377, 23563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr2377, pr23563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr602883577999 : Nat.Prime 602883577999 := 
  lucas 3 [2, 3, 3, 13, 2576425547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr2576425547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4173160126909079 : Nat.Prime 4173160126909079 := 
  lucas 11 [2, 3461, 602883577999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3461, pr602883577999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1823670975459267587 : Extra.Classified 1823670975459267587 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [19, 23, 4173160126909079] ⟨pr19, pr23, pr4173160126909079, trivial⟩ (by decide +kernel)⟩
theorem pr2777 : Nat.Prime 2777 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr13259 : Nat.Prime 13259 := 
  lucas 6 [2, 7, 947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr167423 : Nat.Prime 167423 := 
  lucas 5 [2, 97, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2913495047 : Nat.Prime 2913495047 := 
  lucas 5 [2, 7, 11, 113, 167423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr113, pr167423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1823685125367219221 : Extra.Classified 1823685125367219221 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 2777, 13259, 2913495047] ⟨pr17, pr2777, pr13259, pr2913495047, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr9619 : Nat.Prime 9619 := by norm_num
theorem pr14755547 : Nat.Prime 14755547 := 
  lucas 2 [2, 13, 59, 9619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr59, pr9619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr114325978157 : Nat.Prime 114325978157 := 
  lucas 2 [2, 2, 13, 149, 14755547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr149, pr14755547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2057867606827 : Nat.Prime 2057867606827 := 
  lucas 3 [2, 3, 3, 114325978157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr114325978157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1824001242649145617 : Extra.Classified 1824001242649145617 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 269, 659, 2057867606827] ⟨pr5, pr269, pr659, pr2057867606827, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3041 : Nat.Prime 3041 := by norm_num
theorem pr36493 : Nat.Prime 36493 := 
  lucas 2 [2, 2, 3, 3041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr12595048049 : Nat.Prime 12595048049 := 
  lucas 3 [2, 2, 2, 2, 11, 37, 53, 36493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr37, pr53, pr36493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr107322883037354863 : Nat.Prime 107322883037354863 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 89, 197, 12595048049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr89, pr197, pr12595048049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1824489011635032703 : Extra.Classified 1824489011635032703 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 107322883037354863] ⟨pr17, pr107322883037354863, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr167677 : Nat.Prime 167677 := 
  lucas 7 [2, 2, 3, 89, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5701019 : Nat.Prime 5701019 := 
  lucas 2 [2, 17, 167677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr167677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991977307 : Nat.Prime 991977307 := 
  lucas 2 [2, 3, 29, 5701019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr5701019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr441158099832883 : Nat.Prime 441158099832883 := 
  lucas 2 [2, 3, 3, 31, 797, 991977307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr797, pr991977307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1825071059008636987 : Extra.Classified 1825071059008636987 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 197, 441158099832883] ⟨pr3, pr7, pr197, pr441158099832883, trivial⟩ (by decide +kernel)⟩
theorem pr93871 : Nat.Prime 93871 := 
  lucas 3 [2, 3, 3, 5, 7, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr6451 : Nat.Prime 6451 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1819183 : Nat.Prime 1819183 := 
  lucas 3 [2, 3, 47, 6451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr6451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2778314491457 : Nat.Prime 2778314491457 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 7, 487, 1819183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr487, pr1819183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1825622117392928521 : Extra.Classified 1825622117392928521 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 93871, 2778314491457] ⟨pr7, pr93871, pr2778314491457, trivial⟩ (by decide +kernel)⟩
theorem pr3889 : Nat.Prime 3889 := by norm_num
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr762886073 : Nat.Prime 762886073 := 
  lucas 3 [2, 2, 2, 13, 1867, 3929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr1867, pr3929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr427216200881 : Nat.Prime 427216200881 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 762886073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr762886073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1825926741943604203 : Extra.Classified 1825926741943604203 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 157, 3889, 427216200881] ⟨pr7, pr157, pr3889, pr427216200881, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr10843704961 : Nat.Prime 10843704961 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 367, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr11, pr367, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1826006254144604023 : Extra.Classified 1826006254144604023 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 241, 283, 823, 10843704961] ⟨pr3, pr241, pr283, pr823, pr10843704961, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr54367 : Nat.Prime 54367 := 
  lucas 5 [2, 3, 13, 17, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr17, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326203 : Nat.Prime 326203 := 
  lucas 3 [2, 3, 54367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr54367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr7451 : Nat.Prime 7451 := by norm_num
theorem pr3221112007 : Nat.Prime 3221112007 := 
  lucas 6 [2, 3, 3, 7, 47, 73, 7451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr47, pr73, pr7451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23116200800427263 : Nat.Prime 23116200800427263 := 
  lucas 5 [2, 11, 326203, 3221112007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr326203, pr3221112007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1826179863233754289 : Extra.Classified 1826179863233754289 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [79, 23116200800427263] ⟨pr79, pr23116200800427263, trivial⟩ (by decide +kernel)⟩
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr109789 : Nat.Prime 109789 := 
  lucas 10 [2, 2, 3, 7, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr14411 : Nat.Prime 14411 := 
  lucas 2 [2, 5, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86467 : Nat.Prime 86467 := 
  lucas 2 [2, 3, 14411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2939879 : Nat.Prime 2939879 := 
  lucas 13 [2, 17, 86467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr86467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41158307 : Nat.Prime 41158307 := 
  lucas 2 [2, 7, 2939879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2939879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1826981026650032807 : Extra.Classified 1826981026650032807 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 13, 1481, 109789, 41158307] ⟨pr3, pr7, pr13, pr1481, pr109789, pr41158307, trivial⟩ (by decide +kernel)⟩
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr6863 : Nat.Prime 6863 := by norm_num
theorem pr45515417 : Nat.Prime 45515417 := 
  lucas 3 [2, 2, 2, 829, 6863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr829, pr6863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr31019 : Nat.Prime 31019 := 
  lucas 2 [2, 13, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62039 : Nat.Prime 62039 := 
  lucas 17 [2, 31019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5735009239 : Nat.Prime 5735009239 := 
  lucas 3 [2, 3, 7, 31, 71, 62039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr71, pr62039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1827219359083571833 : Extra.Classified 1827219359083571833 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 45515417, 5735009239] ⟨pr7, pr45515417, pr5735009239, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr108223543 : Nat.Prime 108223543 := 
  lucas 5 [2, 3, 3, 7, 31, 103, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr31, pr103, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr2412113167 : Nat.Prime 2412113167 := 
  lucas 5 [2, 3, 3, 59, 1031, 2203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59, pr1031, pr2203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1827332031347834771 : Extra.Classified 1827332031347834771 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 108223543, 2412113167] ⟨pr7, pr108223543, pr2412113167, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr132851 : Nat.Prime 132851 := 
  lucas 2 [2, 5, 5, 2657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr2657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197712578029 : Nat.Prime 197712578029 := 
  lucas 2 [2, 2, 3, 7, 7, 2531, 132851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr2531, pr132851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37565389825511 : Nat.Prime 37565389825511 := 
  lucas 7 [2, 5, 19, 197712578029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr197712578029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1827744041960238217 : Extra.Classified 1827744041960238217 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 37, 263, 37565389825511] ⟨pr5, pr37, pr263, pr37565389825511, trivial⟩ (by decide +kernel)⟩
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr234721 : Nat.Prime 234721 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 3, 5, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr813542987 : Nat.Prime 813542987 := 
  lucas 2 [2, 1733, 234721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1733, pr234721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr123515350458289 : Nat.Prime 123515350458289 := 
  lucas 7 [2, 2, 2, 2, 3, 3163, 813542987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3163, pr813542987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr494061401833157 : Nat.Prime 494061401833157 := 
  lucas 2 [2, 2, 123515350458289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr123515350458289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1828521248184514073 : Extra.Classified 1828521248184514073 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3701, 494061401833157] ⟨pr3701, pr494061401833157, trivial⟩ (by decide +kernel)⟩
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr40361 : Nat.Prime 40361 := 
  lucas 3 [2, 2, 2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr101929 : Nat.Prime 101929 := 
  lucas 17 [2, 2, 2, 3, 31, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr33247053586851833 : Nat.Prime 33247053586851833 := 
  lucas 3 [2, 2, 2, 7, 13, 17, 653, 40361, 101929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr17, pr653, pr40361, pr101929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1828587947276859007 : Extra.Classified 1828587947276859007 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 11, 33247053586851833] ⟨pr5, pr11, pr33247053586851833, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr5687501 : Nat.Prime 5687501 := 
  lucas 2 [2, 2, 5, 5, 5, 5, 5, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr5, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11375003 : Nat.Prime 11375003 := 
  lucas 2 [2, 5687501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5687501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273000073 : Nat.Prime 273000073 := 
  lucas 10 [2, 2, 2, 3, 11375003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11375003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr423781835318923 : Nat.Prime 423781835318923 := 
  lucas 2 [2, 3, 293, 883, 273000073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr293, pr883, pr273000073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1828618619401169129 : Extra.Classified 1828618619401169129 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 863, 423781835318923] ⟨pr5, pr863, pr423781835318923, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr61161413 : Nat.Prime 61161413 := 
  lucas 2 [2, 2, 13, 167, 7043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr167, pr7043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr208698398477729 : Nat.Prime 208698398477729 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 3677, 61161413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr3677, pr61161413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1828824065860343323 : Extra.Classified 1828824065860343323 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 23, 127, 208698398477729] ⟨pr3, pr23, pr127, pr208698398477729, trivial⟩ (by decide +kernel)⟩
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr4400839 : Nat.Prime 4400839 := 
  lucas 3 [2, 3, 3, 3, 13, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr876356673427 : Nat.Prime 876356673427 := 
  lucas 2 [2, 3, 3, 13, 23, 37, 4400839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr23, pr37, pr4400839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1829076438306408503 : Extra.Classified 1829076438306408503 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 31, 5179, 876356673427] ⟨pr13, pr31, pr5179, pr876356673427, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr40111 : Nat.Prime 40111 := 
  lucas 3 [2, 3, 5, 7, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr16097 : Nat.Prime 16097 := 
  lucas 3 [2, 2, 2, 2, 2, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr108011 : Nat.Prime 108011 := 
  lucas 7 [2, 5, 7, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr45604869947411 : Nat.Prime 45604869947411 := 
  lucas 2 [2, 5, 43, 61, 16097, 108011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr61, pr16097, pr108011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1829256938460602653 : Extra.Classified 1829256938460602653 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [40111, 45604869947411] ⟨pr40111, pr45604869947411, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10639 : Nat.Prime 10639 := 
  lucas 6 [2, 3, 3, 3, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42557 : Nat.Prime 42557 := 
  lucas 2 [2, 2, 10639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr10639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27612002969 : Nat.Prime 27612002969 := 
  lucas 3 [2, 2, 2, 11, 73, 101, 42557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr73, pr101, pr42557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr662688071257 : Nat.Prime 662688071257 := 
  lucas 5 [2, 2, 2, 3, 27612002969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr27612002969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1829983287812998999 : Extra.Classified 1829983287812998999 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 227, 811, 662688071257] ⟨pr3, pr5, pr227, pr811, pr662688071257, trivial⟩ (by decide +kernel)⟩
theorem pr100511 : Nat.Prime 100511 := 
  lucas 11 [2, 5, 19, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4824529 : Nat.Prime 4824529 := 
  lucas 7 [2, 2, 2, 2, 3, 100511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr100511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2833 : Nat.Prime 2833 := by norm_num
theorem pr4181509 : Nat.Prime 4181509 := 
  lucas 2 [2, 2, 3, 3, 41, 2833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr2833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379547208913 : Nat.Prime 379547208913 := 
  lucas 5 [2, 2, 2, 2, 3, 31, 61, 4181509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr61, pr4181509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1831136516269831073 : Extra.Classified 1831136516269831073 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [4824529, 379547208913] ⟨pr4824529, pr379547208913, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1623767 : Nat.Prime 1623767 := 
  lucas 5 [2, 43, 79, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr79, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr109541 : Nat.Prime 109541 := 
  lucas 2 [2, 2, 5, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7333 : Nat.Prime 7333 := by norm_num
theorem pr20884867979 : Nat.Prime 20884867979 := 
  lucas 2 [2, 13, 7333, 109541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr7333, pr109541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr375927623623 : Nat.Prime 375927623623 := 
  lucas 3 [2, 3, 3, 20884867979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr20884867979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1831256608882345571 : Extra.Classified 1831256608882345571 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 1623767, 375927623623] ⟨pr3, pr1623767, pr375927623623, trivial⟩ (by decide +kernel)⟩
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr20693 : Nat.Prime 20693 := 
  lucas 2 [2, 2, 7, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr175939 : Nat.Prime 175939 := 
  lucas 2 [2, 3, 7, 59, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr59, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr2715966472343 : Nat.Prime 2715966472343 := 
  lucas 5 [2, 373, 20693, 175939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr373, pr20693, pr175939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1832334928465630171 : Extra.Classified 1832334928465630171 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 31, 3109, 2715966472343] ⟨pr7, pr31, pr3109, pr2715966472343, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1823669775321115829, 1823670975459267587, 1823685125367219221, 1824001242649145617, 1824489011635032703, 1825071059008636987, 1825622117392928521, 1825926741943604203, 1826006254144604023, 1826179863233754289, 1826981026650032807, 1827219359083571833, 1827332031347834771, 1827744041960238217, 1828521248184514073, 1828587947276859007, 1828618619401169129, 1828824065860343323, 1829076438306408503, 1829256938460602653, 1829983287812998999, 1831136516269831073, 1831256608882345571, 1832334928465630171]
theorem checked : Safe Extra.Classified entries :=
  cons item1823669775321115829 (
  cons item1823670975459267587 (
  cons item1823685125367219221 (
  cons item1824001242649145617 (
  cons item1824489011635032703 (
  cons item1825071059008636987 (
  cons item1825622117392928521 (
  cons item1825926741943604203 (
  cons item1826006254144604023 (
  cons item1826179863233754289 (
  cons item1826981026650032807 (
  cons item1827219359083571833 (
  cons item1827332031347834771 (
  cons item1827744041960238217 (
  cons item1828521248184514073 (
  cons item1828587947276859007 (
  cons item1828618619401169129 (
  cons item1828824065860343323 (
  cons item1829076438306408503 (
  cons item1829256938460602653 (
  cons item1829983287812998999 (
  cons item1831136516269831073 (
  cons item1831256608882345571 (
  cons item1832334928465630171 (nil))))))))))))))))))))))))
end Sieve.Check15b110
