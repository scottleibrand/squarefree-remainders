import Extra
namespace Sieve.Check15b82
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr6173 : Nat.Prime 6173 := by norm_num
theorem pr74077 : Nat.Prime 74077 := 
  lucas 5 [2, 2, 3, 6173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr444463 : Nat.Prime 444463 := 
  lucas 31 [2, 3, 74077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr74077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr195271 : Nat.Prime 195271 := 
  lucas 6 [2, 3, 5, 23, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3124466441029 : Nat.Prime 3124466441029 := 
  lucas 7 [2, 2, 3, 3, 195271, 444463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr195271, pr444463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1421685346597692509 : Extra.Classified 1421685346597692509 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [353, 1289, 3124466441029] ⟨pr353, pr1289, pr3124466441029, trivial⟩ (by decide +kernel)⟩
theorem pr7529 : Nat.Prime 7529 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr1651691 : Nat.Prime 1651691 := 
  lucas 2 [2, 5, 331, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr331, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr3810979 : Nat.Prime 3810979 := 
  lucas 3 [2, 3, 3, 193, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr193, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38109791 : Nat.Prime 38109791 := 
  lucas 11 [2, 5, 3810979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3810979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1421752240244245079 : Extra.Classified 1421752240244245079 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7529, 1651691, 38109791] ⟨pr3, pr7529, pr1651691, pr38109791, trivial⟩ (by decide +kernel)⟩
theorem pr8011 : Nat.Prime 8011 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr336463 : Nat.Prime 336463 := 
  lucas 6 [2, 3, 7, 8011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr8011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr159521 : Nat.Prime 159521 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6133 : Nat.Prime 6133 := by norm_num
theorem pr24533 : Nat.Prime 24533 := 
  lucas 2 [2, 2, 6133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294397 : Nat.Prime 294397 := 
  lucas 2 [2, 2, 3, 24533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr24533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4226625345331 : Nat.Prime 4226625345331 := 
  lucas 2 [2, 3, 3, 5, 159521, 294397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr159521, pr294397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1422103043566104257 : Extra.Classified 1422103043566104257 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [336463, 4226625345331] ⟨pr336463, pr4226625345331, trivial⟩ (by decide +kernel)⟩
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4138291 : Nat.Prime 4138291 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr549037 : Nat.Prime 549037 := 
  lucas 2 [2, 2, 3, 3, 101, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr101, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48315257 : Nat.Prime 48315257 := 
  lucas 3 [2, 2, 2, 11, 549037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr549037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1422191665472763187 : Extra.Classified 1422191665472763187 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 2371, 4138291, 48315257] ⟨pr3, pr2371, pr4138291, pr48315257, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr220793 : Nat.Prime 220793 := 
  lucas 3 [2, 2, 2, 11, 13, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2385961 : Nat.Prime 2385961 := 
  lucas 17 [2, 2, 2, 3, 5, 59, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr59, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14315767 : Nat.Prime 14315767 := 
  lucas 5 [2, 3, 2385961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2385961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1422960588007734199 : Extra.Classified 1422960588007734199 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [191, 2357, 220793, 14315767] ⟨pr191, pr2357, pr220793, pr14315767, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13633 : Nat.Prime 13633 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1363301 : Nat.Prime 1363301 := 
  lucas 2 [2, 2, 5, 5, 13633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr13633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16359613 : Nat.Prime 16359613 := 
  lucas 2 [2, 2, 3, 1363301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1363301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163596131 : Nat.Prime 163596131 := 
  lucas 2 [2, 5, 16359613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr16359613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr44381 : Nat.Prime 44381 := 
  lucas 2 [2, 2, 5, 7, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr355049 : Nat.Prime 355049 := 
  lucas 3 [2, 2, 2, 44381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr44381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr2900040233 : Nat.Prime 2900040233 := 
  lucas 3 [2, 2, 2, 1021, 355049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1021, pr355049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1423306085589416081 : Extra.Classified 1423306085589416081 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 163596131, 2900040233] ⟨pr3, pr163596131, pr2900040233, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr9091 : Nat.Prime 9091 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr10861 : Nat.Prime 10861 := 
  lucas 2 [2, 2, 3, 5, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr629939 : Nat.Prime 629939 := 
  lucas 2 [2, 29, 10861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr10861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr95178743389 : Nat.Prime 95178743389 := 
  lucas 2 [2, 2, 3, 3, 3, 1399, 629939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr1399, pr629939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1423369077865761359 : Extra.Classified 1423369077865761359 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 47, 9091, 95178743389] ⟨pr5, pr7, pr47, pr9091, pr95178743389, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr60317 : Nat.Prime 60317 := 
  lucas 2 [2, 2, 17, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5481797631577 : Nat.Prime 5481797631577 := 
  lucas 10 [2, 2, 2, 3, 7, 53, 59, 173, 60317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr53, pr59, pr173, pr60317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26860808394727301 : Nat.Prime 26860808394727301 := 
  lucas 3 [2, 2, 5, 5, 7, 7, 5481797631577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr7, pr5481797631577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1423622844920547209 : Extra.Classified 1423622844920547209 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [53, 26860808394727301] ⟨pr53, pr26860808394727301, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr436819 : Nat.Prime 436819 := 
  lucas 2 [2, 3, 47, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34687 : Nat.Prime 34687 := 
  lucas 5 [2, 3, 3, 41, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr21436567 : Nat.Prime 21436567 := 
  lucas 3 [2, 3, 103, 34687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr34687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599289584663873 : Nat.Prime 599289584663873 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 436819, 21436567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr436819, pr21436567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1198579169327747 : Nat.Prime 1198579169327747 := 
  lucas 2 [2, 599289584663873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr599289584663873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1425110632330691191 : Extra.Classified 1425110632330691191 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [29, 41, 1198579169327747] ⟨pr29, pr41, pr1198579169327747, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr43037 : Nat.Prime 43037 := 
  lucas 2 [2, 2, 7, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11376572729 : Nat.Prime 11376572729 := 
  lucas 3 [2, 2, 2, 173, 191, 43037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr173, pr191, pr43037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1903414383288991 : Nat.Prime 1903414383288991 := 
  lucas 6 [2, 3, 3, 5, 11, 13, 13, 11376572729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr13, pr13, pr11376572729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1425657373083454387 : Extra.Classified 1425657373083454387 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 107, 1903414383288991] ⟨pr7, pr107, pr1903414383288991, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr38317 : Nat.Prime 38317 := 
  lucas 2 [2, 2, 3, 31, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3218629 : Nat.Prime 3218629 := 
  lucas 2 [2, 2, 3, 7, 38317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr38317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1110270851 : Nat.Prime 1110270851 := 
  lucas 6 [2, 5, 5, 13, 13, 17, 59, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr13, pr17, pr59, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1425846433594428337 : Extra.Classified 1425846433594428337 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 19, 3218629, 1110270851] ⟨pr3, pr7, pr19, pr3218629, pr1110270851, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr8971 : Nat.Prime 8971 := by norm_num
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr226001 : Nat.Prime 226001 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 5, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr5, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr27572123 : Nat.Prime 27572123 := 
  lucas 2 [2, 61, 226001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr226001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90491707687 : Nat.Prime 90491707687 := 
  lucas 3 [2, 3, 547, 27572123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr547, pr27572123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1426334549672755417 : Extra.Classified 1426334549672755417 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 251, 8971, 90491707687] ⟨pr7, pr251, pr8971, pr90491707687, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr612929 : Nat.Prime 612929 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 61, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr61, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7355149 : Nat.Prime 7355149 := 
  lucas 2 [2, 2, 3, 612929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr612929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161813279 : Nat.Prime 161813279 := 
  lucas 11 [2, 11, 7355149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr7355149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr26729 : Nat.Prime 26729 := 
  lucas 3 [2, 2, 2, 13, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr534581 : Nat.Prime 534581 := 
  lucas 2 [2, 2, 5, 26729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr26729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8815240691 : Nat.Prime 8815240691 := 
  lucas 2 [2, 5, 17, 97, 534581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr97, pr534581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1426423001384952173 : Extra.Classified 1426423001384952173 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [161813279, 8815240691] ⟨pr161813279, pr8815240691, trivial⟩ (by decide +kernel)⟩
theorem pr3617 : Nat.Prime 3617 := by norm_num
theorem pr25169 : Nat.Prime 25169 := 
  lucas 3 [2, 2, 2, 2, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2114197 : Nat.Prime 2114197 := 
  lucas 5 [2, 2, 3, 7, 25169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr25169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr62258897 : Nat.Prime 62258897 := 
  lucas 3 [2, 2, 2, 2, 7, 17, 19, 1721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr17, pr19, pr1721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1428290797451953423 : Extra.Classified 1428290797451953423 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 3617, 2114197, 62258897] ⟨pr3, pr3617, pr2114197, pr62258897, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr22279 : Nat.Prime 22279 := 
  lucas 3 [2, 3, 47, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr13309 : Nat.Prime 13309 := 
  lucas 6 [2, 2, 3, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8302313909 : Nat.Prime 8302313909 := 
  lucas 2 [2, 2, 7, 13309, 22279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13309, pr22279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr3074761956198151 : Nat.Prime 3074761956198151 := 
  lucas 7 [2, 3, 3, 5, 5, 823, 8302313909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr823, pr8302313909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1429764309632141239 : Extra.Classified 1429764309632141239 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 31, 3074761956198151] ⟨pr3, pr5, pr31, pr3074761956198151, trivial⟩ (by decide +kernel)⟩
theorem pr10739 : Nat.Prime 10739 := 
  lucas 6 [2, 7, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr327917 : Nat.Prime 327917 := 
  lucas 2 [2, 2, 73, 1123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr1123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr21157 : Nat.Prime 21157 := 
  lucas 2 [2, 2, 3, 41, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211571 : Nat.Prime 211571 := 
  lucas 2 [2, 5, 21157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr21157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44401745668481 : Nat.Prime 44401745668481 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 5, 211571, 327917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr211571, pr327917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1430491040201456473 : Extra.Classified 1430491040201456473 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 10739, 44401745668481] ⟨pr3, pr10739, pr44401745668481, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr318443 : Nat.Prime 318443 := 
  lucas 5 [2, 89, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr59113 : Nat.Prime 59113 := 
  lucas 7 [2, 2, 2, 3, 3, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr248357 : Nat.Prime 248357 := 
  lucas 2 [2, 2, 29, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88086764047 : Nat.Prime 88086764047 := 
  lucas 3 [2, 3, 59113, 248357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59113, pr248357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1430581283574363967 : Extra.Classified 1430581283574363967 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 318443, 88086764047] ⟨pr3, pr17, pr318443, pr88086764047, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr3371 : Nat.Prime 3371 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr6612978347 : Nat.Prime 6612978347 := 
  lucas 2 [2, 13, 197, 383, 3371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr197, pr383, pr3371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr316986504085099 : Nat.Prime 316986504085099 := 
  lucas 2 [2, 3, 3, 2663, 6612978347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2663, pr6612978347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1431194065944224033 : Extra.Classified 1431194065944224033 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 43, 316986504085099] ⟨pr3, pr5, pr7, pr43, pr316986504085099, trivial⟩ (by decide +kernel)⟩
theorem pr6311 : Nat.Prime 6311 := by norm_num
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr338910697 : Nat.Prime 338910697 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 617, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr617, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1355642789 : Nat.Prime 1355642789 := 
  lucas 2 [2, 2, 338910697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr338910697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45373364147831 : Nat.Prime 45373364147831 := 
  lucas 11 [2, 5, 3347, 1355642789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3347, pr1355642789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1431756505684807717 : Extra.Classified 1431756505684807717 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 6311, 45373364147831] ⟨pr5, pr6311, pr45373364147831, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr5783 : Nat.Prime 5783 := by norm_num
theorem pr4314119 : Nat.Prime 4314119 := 
  lucas 17 [2, 373, 5783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr373, pr5783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr1834009907 : Nat.Prime 1834009907 := 
  lucas 2 [2, 193, 1213, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr193, pr1213, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1432096794461841257 : Extra.Classified 1432096794461841257 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [181, 4314119, 1834009907] ⟨pr181, pr4314119, pr1834009907, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr3413 : Nat.Prime 3413 := by norm_num
theorem pr20479 : Nat.Prime 20479 := 
  lucas 3 [2, 3, 3413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1843111 : Nat.Prime 1843111 := 
  lucas 14 [2, 3, 3, 5, 20479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr20479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr20755062307098923 : Nat.Prime 20755062307098923 := 
  lucas 2 [2, 11, 109, 137, 151, 227, 1843111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr109, pr137, pr151, pr227, pr1843111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1432099299189829783 : Extra.Classified 1432099299189829783 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 23, 20755062307098923] ⟨pr3, pr23, pr20755062307098923, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr50261 : Nat.Prime 50261 := 
  lucas 3 [2, 2, 5, 7, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100523 : Nat.Prime 100523 := 
  lucas 2 [2, 50261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr50261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4229 : Nat.Prime 4229 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr851559899 : Nat.Prime 851559899 := 
  lucas 2 [2, 7, 19, 757, 4229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr757, pr4229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1703119799 : Nat.Prime 1703119799 := 
  lucas 17 [2, 851559899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr851559899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1432110682156562489 : Extra.Classified 1432110682156562489 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 239, 100523, 1703119799] ⟨pr5, pr7, pr239, pr100523, pr1703119799, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr32413 : Nat.Prime 32413 := 
  lucas 5 [2, 2, 3, 37, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142223 : Nat.Prime 142223 := 
  lucas 5 [2, 17, 47, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr47, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9219748199 : Nat.Prime 9219748199 := 
  lucas 7 [2, 32413, 142223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32413, pr142223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr286521192805503101 : Nat.Prime 286521192805503101 := 
  lucas 2 [2, 2, 5, 5, 127, 2447, 9219748199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr127, pr2447, pr9219748199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1432605964027531889 : Extra.Classified 1432605964027531889 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 286521192805503101] ⟨pr5, pr286521192805503101, trivial⟩ (by decide +kernel)⟩
theorem pr9857 : Nat.Prime 9857 := by norm_num
theorem pr1557407 : Nat.Prime 1557407 := 
  lucas 5 [2, 79, 9857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr9857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383122123 : Nat.Prime 383122123 := 
  lucas 2 [2, 3, 41, 1557407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr1557407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr538484273830469 : Nat.Prime 538484273830469 := 
  lucas 3 [2, 2, 7, 7, 71, 101, 383122123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr71, pr101, pr383122123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1432906652662878073 : Extra.Classified 1432906652662878073 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 887, 538484273830469] ⟨pr3, pr887, pr538484273830469, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1421685346597692509, 1421752240244245079, 1422103043566104257, 1422191665472763187, 1422960588007734199, 1423306085589416081, 1423369077865761359, 1423622844920547209, 1425110632330691191, 1425657373083454387, 1425846433594428337, 1426334549672755417, 1426423001384952173, 1428290797451953423, 1429764309632141239, 1430491040201456473, 1430581283574363967, 1431194065944224033, 1431756505684807717, 1432096794461841257, 1432099299189829783, 1432110682156562489, 1432605964027531889, 1432906652662878073]
theorem checked : Safe Extra.Classified entries :=
  cons item1421685346597692509 (
  cons item1421752240244245079 (
  cons item1422103043566104257 (
  cons item1422191665472763187 (
  cons item1422960588007734199 (
  cons item1423306085589416081 (
  cons item1423369077865761359 (
  cons item1423622844920547209 (
  cons item1425110632330691191 (
  cons item1425657373083454387 (
  cons item1425846433594428337 (
  cons item1426334549672755417 (
  cons item1426423001384952173 (
  cons item1428290797451953423 (
  cons item1429764309632141239 (
  cons item1430491040201456473 (
  cons item1430581283574363967 (
  cons item1431194065944224033 (
  cons item1431756505684807717 (
  cons item1432096794461841257 (
  cons item1432099299189829783 (
  cons item1432110682156562489 (
  cons item1432605964027531889 (
  cons item1432906652662878073 (nil))))))))))))))))))))))))
end Sieve.Check15b82
