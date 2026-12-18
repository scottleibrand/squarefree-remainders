import Extra
namespace Sieve.Check15b25
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr309541 : Nat.Prime 309541 := 
  lucas 18 [2, 2, 3, 5, 7, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3714493 : Nat.Prime 3714493 := 
  lucas 2 [2, 2, 3, 309541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr309541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr2969 : Nat.Prime 2969 := by norm_num
theorem pr1953400109 : Nat.Prime 1953400109 := 
  lucas 2 [2, 2, 11, 19, 787, 2969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19, pr787, pr2969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item573215391455299735 : Extra.Classified 573215391455299735 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [79, 3714493, 1953400109] ⟨pr79, pr3714493, pr1953400109, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr741691 : Nat.Prime 741691 := 
  lucas 2 [2, 3, 3, 3, 5, 41, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr41, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr63127 : Nat.Prime 63127 := 
  lucas 3 [2, 3, 3, 3, 7, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr252509 : Nat.Prime 252509 := 
  lucas 2 [2, 2, 63127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr63127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1275675469 : Nat.Prime 1275675469 := 
  lucas 2 [2, 2, 3, 421, 252509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr421, pr252509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr257686444739 : Nat.Prime 257686444739 := 
  lucas 2 [2, 101, 1275675469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr1275675469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item573371150654740979 : Extra.Classified 573371150654740979 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 741691, 257686444739] ⟨pr3, pr741691, pr257686444739, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr5569009 : Nat.Prime 5569009 := 
  lucas 7 [2, 2, 2, 2, 3, 181, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr181, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6133 : Nat.Prime 6133 := by norm_num
theorem pr24533 : Nat.Prime 24533 := 
  lucas 2 [2, 2, 6133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191266645943923369 : Nat.Prime 191266645943923369 := 
  lucas 23 [2, 2, 2, 3, 7, 13, 641, 24533, 5569009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr13, pr641, pr24533, pr5569009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item573799937831770171 : Extra.Classified 573799937831770171 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 191266645943923369] ⟨pr3, pr191266645943923369, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr3140224993 : Nat.Prime 3140224993 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 3, 151, 163, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr151, pr163, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr10987 : Nat.Prime 10987 := 
  lucas 2 [2, 3, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2001095815889279 : Nat.Prime 2001095815889279 := 
  lucas 7 [2, 29, 10987, 3140224993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr10987, pr3140224993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item574314499160223329 : Extra.Classified 574314499160223329 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 41, 2001095815889279] ⟨pr7, pr41, pr2001095815889279, trivial⟩ (by decide +kernel)⟩
theorem pr13267 : Nat.Prime 13267 := 
  lucas 3 [2, 3, 3, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4931 : Nat.Prime 4931 := by norm_num
theorem pr7199261 : Nat.Prime 7199261 := 
  lucas 2 [2, 2, 5, 73, 4931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr73, pr4931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2888761070339 : Nat.Prime 2888761070339 := 
  lucas 2 [2, 11, 13, 23, 61, 7199261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr23, pr61, pr7199261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item574877896802816791 : Extra.Classified 574877896802816791 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 13267, 2888761070339] ⟨pr3, pr5, pr13267, pr2888761070339, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr10264089463 : Nat.Prime 10264089463 := 
  lucas 3 [2, 3, 11, 59, 103, 157, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr59, pr103, pr157, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item575519351213739773 : Extra.Classified 575519351213739773 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 7, 379, 1409, 10264089463] ⟨pr3, pr5, pr7, pr379, pr1409, pr10264089463, trivial⟩ (by decide +kernel)⟩
theorem pr3947 : Nat.Prime 3947 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr32561 : Nat.Prime 32561 := 
  lucas 6 [2, 2, 2, 2, 5, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65123 : Nat.Prime 65123 := 
  lucas 2 [2, 32561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr747749719 : Nat.Prime 747749719 := 
  lucas 6 [2, 3, 3, 3, 3, 41, 103, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr41, pr103, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item576605842318125029 : Extra.Classified 576605842318125029 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3947, 65123, 747749719] ⟨pr3, pr3947, pr65123, pr747749719, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr59341 : Nat.Prime 59341 := 
  lucas 14 [2, 2, 3, 5, 23, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5437 : Nat.Prime 5437 := by norm_num
theorem pr49476701 : Nat.Prime 49476701 := 
  lucas 2 [2, 2, 5, 5, 7, 13, 5437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr13, pr5437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583254433 : Nat.Prime 1583254433 := 
  lucas 3 [2, 2, 2, 2, 2, 49476701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr49476701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104494792579 : Nat.Prime 104494792579 := 
  lucas 2 [2, 3, 11, 1583254433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1583254433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item576676770238034923 : Extra.Classified 576676770238034923 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 31, 59341, 104494792579] ⟨pr3, pr31, pr59341, pr104494792579, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr8204167 : Nat.Prime 8204167 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 3, 17, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr17, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5562425227 : Nat.Prime 5562425227 := 
  lucas 2 [2, 3, 113, 8204167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr113, pr8204167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4919 : Nat.Prime 4919 := by norm_num
theorem pr82467771050521583 : Nat.Prime 82467771050521583 := 
  lucas 10 [2, 11, 137, 4919, 5562425227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr137, pr4919, pr5562425227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item577274397353659273 : Extra.Classified 577274397353659273 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 82467771050521583] ⟨pr7, pr82467771050521583, trivial⟩ (by decide +kernel)⟩
theorem pr3559 : Nat.Prime 3559 := by norm_num
theorem pr106019 : Nat.Prime 106019 := 
  lucas 2 [2, 11, 61, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr61, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2544457 : Nat.Prime 2544457 := 
  lucas 7 [2, 2, 2, 3, 106019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr106019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr193181 : Nat.Prime 193181 := 
  lucas 2 [2, 2, 5, 13, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54069482248871 : Nat.Prime 54069482248871 := 
  lucas 13 [2, 5, 11, 193181, 2544457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr193181, pr2544457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item577299861971195731 : Extra.Classified 577299861971195731 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 3559, 54069482248871] ⟨pr3, pr3559, pr54069482248871, trivial⟩ (by decide +kernel)⟩
theorem pr5009 : Nat.Prime 5009 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr2741119 : Nat.Prime 2741119 := 
  lucas 3 [2, 3, 409, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr409, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17954329451 : Nat.Prime 17954329451 := 
  lucas 2 [2, 5, 5, 131, 2741119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr131, pr2741119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1618798251961063 : Nat.Prime 1618798251961063 := 
  lucas 6 [2, 3, 3, 5009, 17954329451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5009, pr17954329451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item577910975950099523 : Extra.Classified 577910975950099523 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 17, 1618798251961063] ⟨pr3, pr7, pr17, pr1618798251961063, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22943 : Nat.Prime 22943 := 
  lucas 5 [2, 11471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45887 : Nat.Prime 45887 := 
  lucas 5 [2, 22943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr8053 : Nat.Prime 8053 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr117731719331 : Nat.Prime 117731719331 := 
  lucas 6 [2, 5, 59, 71, 349, 8053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59, pr71, pr349, pr8053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item578052028328750887 : Extra.Classified 578052028328750887 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [107, 45887, 117731719331] ⟨pr107, pr45887, pr117731719331, trivial⟩ (by decide +kernel)⟩
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr32206901 : Nat.Prime 32206901 := 
  lucas 2 [2, 2, 5, 5, 11, 19, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr19, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193241407 : Nat.Prime 193241407 := 
  lucas 3 [2, 3, 32206901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr32206901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3478345327 : Nat.Prime 3478345327 := 
  lucas 3 [2, 3, 3, 193241407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr193241407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118263741119 : Nat.Prime 118263741119 := 
  lucas 19 [2, 17, 3478345327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr3478345327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236527482239 : Nat.Prime 236527482239 := 
  lucas 11 [2, 118263741119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr118263741119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr473054964479 : Nat.Prime 473054964479 := 
  lucas 11 [2, 236527482239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr236527482239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item579003665708470241 : Extra.Classified 579003665708470241 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 163, 2503, 473054964479] ⟨pr3, pr163, pr2503, pr473054964479, trivial⟩ (by decide +kernel)⟩
theorem pr20359 : Nat.Prime 20359 := 
  lucas 11 [2, 3, 3, 3, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr33151 : Nat.Prime 33151 := 
  lucas 3 [2, 3, 5, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326404747 : Nat.Prime 326404747 := 
  lucas 2 [2, 3, 3, 547, 33151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr547, pr33151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr115867001721400429 : Nat.Prime 115867001721400429 := 
  lucas 10 [2, 2, 3, 1453, 20359, 326404747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1453, pr20359, pr326404747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item579335008607002273 : Extra.Classified 579335008607002273 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 115867001721400429] ⟨pr5, pr115867001721400429, trivial⟩ (by decide +kernel)⟩
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr11909 : Nat.Prime 11909 := 
  lucas 2 [2, 2, 13, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr635607149 : Nat.Prime 635607149 := 
  lucas 2 [2, 2, 11, 1213, 11909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1213, pr11909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr15229777 : Nat.Prime 15229777 := 
  lucas 5 [2, 2, 2, 2, 3, 97, 3271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr97, pr3271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193603102777515461 : Nat.Prime 193603102777515461 := 
  lucas 2 [2, 2, 5, 15229777, 635607149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr15229777, pr635607149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item580809308332546399 : Extra.Classified 580809308332546399 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 193603102777515461] ⟨pr3, pr193603102777515461, trivial⟩ (by decide +kernel)⟩
theorem pr55807 : Nat.Prime 55807 := 
  lucas 3 [2, 3, 71, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr122506782161 : Nat.Prime 122506782161 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 47, 53, 53, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr47, pr53, pr53, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item581122559325009307 : Extra.Classified 581122559325009307 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 17, 55807, 122506782161] ⟨pr5, pr17, pr55807, pr122506782161, trivial⟩ (by decide +kernel)⟩
theorem pr19717 : Nat.Prime 19717 := 
  lucas 2 [2, 2, 3, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21881 : Nat.Prime 21881 := 
  lucas 3 [2, 2, 2, 5, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr64149559 : Nat.Prime 64149559 := 
  lucas 3 [2, 3, 11, 823, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr823, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item581193799618834327 : Extra.Classified 581193799618834327 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 19717, 21881, 64149559] ⟨pr3, pr7, pr19717, pr21881, pr64149559, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr4352069 : Nat.Prime 4352069 := 
  lucas 2 [2, 2, 7, 17, 41, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr41, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr3211666800677353 : Nat.Prime 3211666800677353 := 
  lucas 5 [2, 2, 2, 3, 3, 71, 241, 599, 4352069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71, pr241, pr599, pr4352069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item581311690922604989 : Extra.Classified 581311690922604989 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [181, 3211666800677353] ⟨pr181, pr3211666800677353, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr17783 : Nat.Prime 17783 := 
  lucas 5 [2, 17, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4217 : Nat.Prime 4217 := by norm_num
theorem pr474137 : Nat.Prime 474137 := 
  lucas 3 [2, 2, 2, 13, 47, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr47, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr213335793412843 : Nat.Prime 213335793412843 := 
  lucas 2 [2, 3, 4217, 17783, 474137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4217, pr17783, pr474137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27733653143669591 : Nat.Prime 27733653143669591 := 
  lucas 19 [2, 5, 13, 213335793412843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr213335793412843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item582406716017061427 : Extra.Classified 582406716017061427 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 27733653143669591] ⟨pr3, pr7, pr27733653143669591, trivial⟩ (by decide +kernel)⟩
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr336109 : Nat.Prime 336109 := 
  lucas 6 [2, 2, 3, 37, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64439 : Nat.Prime 64439 := 
  lucas 7 [2, 11, 29, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247767439489 : Nat.Prime 247767439489 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 17, 19, 31, 64439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr19, pr31, pr64439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item582938064234474491 : Extra.Classified 582938064234474491 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 336109, 247767439489] ⟨pr7, pr336109, pr247767439489, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr8059 : Nat.Prime 8059 := by norm_num
theorem pr180682781 : Nat.Prime 180682781 := 
  lucas 2 [2, 2, 5, 19, 59, 8059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr59, pr8059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56373027673 : Nat.Prime 56373027673 := 
  lucas 10 [2, 2, 2, 3, 13, 180682781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr180682781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174192655509571 : Nat.Prime 174192655509571 := 
  lucas 2 [2, 3, 5, 103, 56373027673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr103, pr56373027673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item584067973923591691 : Extra.Classified 584067973923591691 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 479, 174192655509571] ⟨pr7, pr479, pr174192655509571, trivial⟩ (by decide +kernel)⟩
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr302189 : Nat.Prime 302189 := 
  lucas 2 [2, 2, 31, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr17167 : Nat.Prime 17167 := 
  lucas 3 [2, 3, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34917679 : Nat.Prime 34917679 := 
  lucas 3 [2, 3, 3, 113, 17167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr113, pr17167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1933741063021 : Nat.Prime 1933741063021 := 
  lucas 2 [2, 2, 3, 5, 13, 71, 34917679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr71, pr34917679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item584355278093252971 : Extra.Classified 584355278093252971 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [302189, 1933741063021] ⟨pr302189, pr1933741063021, trivial⟩ (by decide +kernel)⟩
theorem pr32029 : Nat.Prime 32029 := 
  lucas 2 [2, 2, 3, 17, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr106979 : Nat.Prime 106979 := 
  lucas 2 [2, 89, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7592969746457 : Nat.Prime 7592969746457 := 
  lucas 3 [2, 2, 2, 277, 32029, 106979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr277, pr32029, pr106979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr592251640223647 : Nat.Prime 592251640223647 := 
  lucas 3 [2, 3, 13, 7592969746457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr7592969746457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item584552368900739621 : Extra.Classified 584552368900739621 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 47, 592251640223647] ⟨pr3, pr7, pr47, pr592251640223647, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr53629 : Nat.Prime 53629 := 
  lucas 6 [2, 2, 3, 41, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214517 : Nat.Prime 214517 := 
  lucas 2 [2, 2, 53629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46335673 : Nat.Prime 46335673 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 214517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr214517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15331 : Nat.Prime 15331 := 
  lucas 2 [2, 3, 5, 7, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183973 : Nat.Prime 183973 := 
  lucas 2 [2, 2, 3, 15331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr15331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1210480813173719 : Nat.Prime 1210480813173719 := 
  lucas 19 [2, 71, 183973, 46335673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr183973, pr46335673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item584662232762910373 : Extra.Classified 584662232762910373 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 23, 1210480813173719] ⟨pr3, pr7, pr23, pr1210480813173719, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [573215391455299735, 573371150654740979, 573799937831770171, 574314499160223329, 574877896802816791, 575519351213739773, 576605842318125029, 576676770238034923, 577274397353659273, 577299861971195731, 577910975950099523, 578052028328750887, 579003665708470241, 579335008607002273, 580809308332546399, 581122559325009307, 581193799618834327, 581311690922604989, 582406716017061427, 582938064234474491, 584067973923591691, 584355278093252971, 584552368900739621, 584662232762910373]
theorem checked : Safe Extra.Classified entries :=
  cons item573215391455299735 (
  cons item573371150654740979 (
  cons item573799937831770171 (
  cons item574314499160223329 (
  cons item574877896802816791 (
  cons item575519351213739773 (
  cons item576605842318125029 (
  cons item576676770238034923 (
  cons item577274397353659273 (
  cons item577299861971195731 (
  cons item577910975950099523 (
  cons item578052028328750887 (
  cons item579003665708470241 (
  cons item579335008607002273 (
  cons item580809308332546399 (
  cons item581122559325009307 (
  cons item581193799618834327 (
  cons item581311690922604989 (
  cons item582406716017061427 (
  cons item582938064234474491 (
  cons item584067973923591691 (
  cons item584355278093252971 (
  cons item584552368900739621 (
  cons item584662232762910373 (nil))))))))))))))))))))))))
end Sieve.Check15b25
