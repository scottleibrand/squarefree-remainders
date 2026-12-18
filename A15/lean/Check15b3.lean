import Extra
namespace Sieve.Check15b3
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7151 : Nat.Prime 7151 := by norm_num
theorem pr14303 : Nat.Prime 14303 := 
  lucas 5 [2, 7151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr151381 : Nat.Prime 151381 := 
  lucas 6 [2, 2, 3, 3, 5, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr58573 : Nat.Prime 58573 := 
  lucas 2 [2, 2, 3, 3, 1627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234293 : Nat.Prime 234293 := 
  lucas 2 [2, 2, 58573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr58573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1405759 : Nat.Prime 1405759 := 
  lucas 3 [2, 3, 234293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr234293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16869109 : Nat.Prime 16869109 := 
  lucas 7 [2, 2, 3, 1405759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1405759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item255675252126233137 : Extra.Classified 255675252126233137 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 14303, 151381, 16869109] ⟨pr7, pr14303, pr151381, pr16869109, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr16476979 : Nat.Prime 16476979 := 
  lucas 2 [2, 3, 7, 17, 47, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr47, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2200467591493 : Nat.Prime 2200467591493 := 
  lucas 6 [2, 2, 3, 31, 359, 16476979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr359, pr16476979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8801870365973 : Nat.Prime 8801870365973 := 
  lucas 2 [2, 2, 2200467591493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2200467591493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item255685532261153773 : Extra.Classified 255685532261153773 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 23, 421, 8801870365973] ⟨pr3, pr23, pr421, pr8801870365973, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr48628207 : Nat.Prime 48628207 := 
  lucas 6 [2, 3, 3, 11, 11, 83, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr11, pr83, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr74747 : Nat.Prime 74747 := 
  lucas 2 [2, 7, 19, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109878091 : Nat.Prime 109878091 := 
  lucas 2 [2, 3, 5, 7, 7, 74747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr74747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1758049457 : Nat.Prime 1758049457 := 
  lucas 3 [2, 2, 2, 2, 109878091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr109878091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item256472378733701821 : Extra.Classified 256472378733701821 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 48628207, 1758049457] ⟨pr3, pr48628207, pr1758049457, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr4767151 : Nat.Prime 4767151 := 
  lucas 6 [2, 3, 5, 5, 61, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr61, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379989606211 : Nat.Prime 379989606211 := 
  lucas 2 [2, 3, 5, 2657, 4767151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2657, pr4767151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4559875274533 : Nat.Prime 4559875274533 := 
  lucas 2 [2, 2, 3, 379989606211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr379989606211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item256661699577638987 : Extra.Classified 256661699577638987 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 11, 17, 43, 4559875274533] ⟨pr7, pr11, pr17, pr43, pr4559875274533, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr37573 : Nat.Prime 37573 := 
  lucas 5 [2, 2, 3, 31, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr8335553 : Nat.Prime 8335553 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 139, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr139, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr516804287 : Nat.Prime 516804287 := 
  lucas 5 [2, 31, 8335553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr8335553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3100825723 : Nat.Prime 3100825723 := 
  lucas 5 [2, 3, 516804287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr516804287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr979860928469 : Nat.Prime 979860928469 := 
  lucas 2 [2, 2, 79, 3100825723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr3100825723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item257714202657560287 : Extra.Classified 257714202657560287 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 37573, 979860928469] ⟨pr7, pr37573, pr979860928469, trivial⟩ (by decide +kernel)⟩
theorem pr2887 : Nat.Prime 2887 := by norm_num
theorem pr28871 : Nat.Prime 28871 := 
  lucas 13 [2, 5, 2887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr3305228417118197 : Nat.Prime 3305228417118197 := 
  lucas 2 [2, 2, 179, 181, 457, 1933, 28871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr179, pr181, pr457, pr1933, pr28871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr85935938845073123 : Nat.Prime 85935938845073123 := 
  lucas 2 [2, 13, 3305228417118197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3305228417118197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item257807816535219385 : Extra.Classified 257807816535219385 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 85935938845073123] ⟨pr3, pr85935938845073123, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr15671 : Nat.Prime 15671 := 
  lucas 13 [2, 5, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr32411 : Nat.Prime 32411 := 
  lucas 2 [2, 5, 7, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr124897 : Nat.Prime 124897 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item257870521303784237 : Extra.Classified 257870521303784237 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 271, 15671, 32411, 124897] ⟨pr3, pr5, pr271, pr15671, pr32411, pr124897, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1484237 : Nat.Prime 1484237 := 
  lucas 2 [2, 2, 13, 17, 23, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr23, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8905423 : Nat.Prime 8905423 := 
  lucas 3 [2, 3, 1484237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1484237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35621693 : Nat.Prime 35621693 := 
  lucas 2 [2, 2, 8905423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8905423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr498703703 : Nat.Prime 498703703 := 
  lucas 5 [2, 7, 35621693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr35621693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7016761101211 : Nat.Prime 7016761101211 := 
  lucas 2 [2, 3, 5, 7, 67, 498703703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr67, pr498703703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item257957188363820009 : Extra.Classified 257957188363820009 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [97, 379, 7016761101211] ⟨pr97, pr379, pr7016761101211, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr102539 : Nat.Prime 102539 := 
  lucas 2 [2, 167, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1230469 : Nat.Prime 1230469 := 
  lucas 2 [2, 2, 3, 102539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr102539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9679 : Nat.Prime 9679 := by norm_num
theorem pr214374770119 : Nat.Prime 214374770119 := 
  lucas 6 [2, 3, 3, 9679, 1230469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr9679, pr1230469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1090738830365473 : Nat.Prime 1090738830365473 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 53, 214374770119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr53, pr214374770119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item258505102796617109 : Extra.Classified 258505102796617109 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 79, 1090738830365473] ⟨pr3, pr79, pr1090738830365473, trivial⟩ (by decide +kernel)⟩
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr662834876047 : Nat.Prime 662834876047 := 
  lucas 3 [2, 3, 7, 83, 83, 1069, 2143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr83, pr83, pr1069, pr2143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1670343887638441 : Nat.Prime 1670343887638441 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 7, 662834876047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr662834876047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item258903302583958357 : Extra.Classified 258903302583958357 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 31, 1670343887638441] ⟨pr5, pr31, pr1670343887638441, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr20929 : Nat.Prime 20929 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr22871 : Nat.Prime 22871 := 
  lucas 7 [2, 5, 2287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr8903357 : Nat.Prime 8903357 := 
  lucas 2 [2, 2, 7, 11, 137, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr137, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item259966420645918799 : Extra.Classified 259966420645918799 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [61, 20929, 22871, 8903357] ⟨pr61, pr20929, pr22871, pr8903357, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr3709 : Nat.Prime 3709 := by norm_num
theorem pr3798017 : Nat.Prime 3798017 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr41033609 : Nat.Prime 41033609 := 
  lucas 3 [2, 2, 2, 7, 11, 29, 2297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr11, pr29, pr2297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item260730934437761617 : Extra.Classified 260730934437761617 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 239, 3798017, 41033609] ⟨pr7, pr239, pr3798017, pr41033609, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr4886689 : Nat.Prime 4886689 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 109, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr109, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr40241 : Nat.Prime 40241 := 
  lucas 3 [2, 2, 2, 2, 5, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3138799 : Nat.Prime 3138799 := 
  lucas 3 [2, 3, 13, 40241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr40241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2542427191 : Nat.Prime 2542427191 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 3138799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr3138799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item260905070738773091 : Extra.Classified 260905070738773091 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 4886689, 2542427191] ⟨pr3, pr7, pr4886689, pr2542427191, trivial⟩ (by decide +kernel)⟩
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr10800203 : Nat.Prime 10800203 := 
  lucas 2 [2, 7, 17, 23, 1973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr23, pr1973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr20147 : Nat.Prime 20147 := 
  lucas 6 [2, 7, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2372184602646583 : Nat.Prime 2372184602646583 := 
  lucas 3 [2, 3, 23, 79, 20147, 10800203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr79, pr20147, pr10800203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23721846026465831 : Nat.Prime 23721846026465831 := 
  lucas 19 [2, 5, 2372184602646583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2372184602646583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item260940306291128237 : Extra.Classified 260940306291128237 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 23721846026465831] ⟨pr11, pr23721846026465831, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr1568309 : Nat.Prime 1568309 := 
  lucas 2 [2, 2, 7, 79, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr79, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr5537657 : Nat.Prime 5537657 := 
  lucas 3 [2, 2, 2, 631, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr631, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77527199 : Nat.Prime 77527199 := 
  lucas 7 [2, 7, 5537657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr5537657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1860652777 : Nat.Prime 1860652777 := 
  lucas 10 [2, 2, 2, 3, 77527199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr77527199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55819583311 : Nat.Prime 55819583311 := 
  lucas 7 [2, 3, 5, 1860652777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1860652777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item262627064648674321 : Extra.Classified 262627064648674321 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 1568309, 55819583311] ⟨pr3, pr1568309, pr55819583311, trivial⟩ (by decide +kernel)⟩
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr237967 : Nat.Prime 237967 := 
  lucas 5 [2, 3, 17, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12670551963133 : Nat.Prime 12670551963133 := 
  lucas 5 [2, 2, 3, 7, 271, 2339, 237967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr271, pr2339, pr237967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263547480833166401 : Nat.Prime 263547480833166401 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 5, 13, 12670551963133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr13, pr12670551963133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item263547480833166433 : Extra.Classified 263547480833166433 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [263547480833166401] ⟨pr263547480833166401, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr5711 : Nat.Prime 5711 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4943 : Nat.Prime 4943 := by norm_num
theorem pr118633 : Nat.Prime 118633 := 
  lucas 5 [2, 2, 2, 3, 4943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr4943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263365261 : Nat.Prime 263365261 := 
  lucas 17 [2, 2, 3, 5, 37, 118633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37, pr118633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item266082104638549921 : Extra.Classified 266082104638549921 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 109, 541, 5711, 263365261] ⟨pr3, pr109, pr541, pr5711, pr263365261, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr3761 : Nat.Prime 3761 := by norm_num
theorem pr14771 : Nat.Prime 14771 := 
  lucas 2 [2, 5, 7, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr620383 : Nat.Prime 620383 := 
  lucas 3 [2, 3, 7, 14771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr14771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125996065003 : Nat.Prime 125996065003 := 
  lucas 2 [2, 3, 3, 3, 3761, 620383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3761, pr620383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr960845991712879 : Nat.Prime 960845991712879 := 
  lucas 6 [2, 3, 31, 41, 125996065003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr41, pr125996065003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item266154339704471579 : Extra.Classified 266154339704471579 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [277, 960845991712879] ⟨pr277, pr960845991712879, trivial⟩ (by decide +kernel)⟩
theorem pr13883 : Nat.Prime 13883 := 
  lucas 2 [2, 11, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83299 : Nat.Prime 83299 := 
  lucas 2 [2, 3, 13883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr147377 : Nat.Prime 147377 := 
  lucas 3 [2, 2, 2, 2, 61, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr61, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr943183 : Nat.Prime 943183 := 
  lucas 3 [2, 3, 3, 61, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item266313572150594123 : Extra.Classified 266313572150594123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [23, 83299, 147377, 943183] ⟨pr23, pr83299, pr147377, pr943183, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr20410393837 : Nat.Prime 20410393837 := 
  lucas 2 [2, 2, 3, 7, 29, 29, 311, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr29, pr29, pr311, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr7655203954080569 : Nat.Prime 7655203954080569 := 
  lucas 3 [2, 2, 2, 173, 271, 20410393837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr173, pr271, pr20410393837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item267932138392820171 : Extra.Classified 267932138392820171 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 7655203954080569] ⟨pr5, pr7, pr7655203954080569, trivial⟩ (by decide +kernel)⟩
theorem pr51461 : Nat.Prime 51461 := 
  lucas 2 [2, 2, 5, 31, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4425647 : Nat.Prime 4425647 := 
  lucas 5 [2, 43, 51461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr51461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59852450029 : Nat.Prime 59852450029 := 
  lucas 6 [2, 2, 3, 7, 7, 23, 4425647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr23, pr4425647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr186739644090481 : Nat.Prime 186739644090481 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 13, 59852450029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr59852450029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item267971389269844331 : Extra.Classified 267971389269844331 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 41, 186739644090481] ⟨pr5, pr7, pr41, pr186739644090481, trivial⟩ (by decide +kernel)⟩
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr12439549 : Nat.Prime 12439549 := 
  lucas 6 [2, 2, 3, 3, 3, 11, 37, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr11, pr37, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49758197 : Nat.Prime 49758197 := 
  lucas 2 [2, 2, 12439549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12439549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2241905324033 : Nat.Prime 2241905324033 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 49758197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr49758197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4483810648067 : Nat.Prime 4483810648067 := 
  lucas 2 [2, 2241905324033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2241905324033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item268450227310419373 : Extra.Classified 268450227310419373 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 2851, 4483810648067] ⟨pr3, pr7, pr2851, pr4483810648067, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr2828893 : Nat.Prime 2828893 := 
  lucas 2 [2, 2, 3, 11, 29, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr29, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr102241850807 : Nat.Prime 102241850807 := 
  lucas 5 [2, 17, 1063, 2828893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1063, pr2828893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item269606546243668867 : Extra.Classified 269606546243668867 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 199, 631, 102241850807] ⟨pr3, pr7, pr199, pr631, pr102241850807, trivial⟩ (by decide +kernel)⟩
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr13457 : Nat.Prime 13457 := 
  lucas 3 [2, 2, 2, 2, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47275248421 : Nat.Prime 47275248421 := 
  lucas 10 [2, 2, 3, 3, 5, 29, 673, 13457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr29, pr673, pr13457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item270309706292868509 : Extra.Classified 270309706292868509 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 29, 47, 839, 47275248421] ⟨pr5, pr29, pr47, pr839, pr47275248421, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [255675252126233137, 255685532261153773, 256472378733701821, 256661699577638987, 257714202657560287, 257807816535219385, 257870521303784237, 257957188363820009, 258505102796617109, 258903302583958357, 259966420645918799, 260730934437761617, 260905070738773091, 260940306291128237, 262627064648674321, 263547480833166433, 266082104638549921, 266154339704471579, 266313572150594123, 267932138392820171, 267971389269844331, 268450227310419373, 269606546243668867, 270309706292868509]
theorem checked : Safe Extra.Classified entries :=
  cons item255675252126233137 (
  cons item255685532261153773 (
  cons item256472378733701821 (
  cons item256661699577638987 (
  cons item257714202657560287 (
  cons item257807816535219385 (
  cons item257870521303784237 (
  cons item257957188363820009 (
  cons item258505102796617109 (
  cons item258903302583958357 (
  cons item259966420645918799 (
  cons item260730934437761617 (
  cons item260905070738773091 (
  cons item260940306291128237 (
  cons item262627064648674321 (
  cons item263547480833166433 (
  cons item266082104638549921 (
  cons item266154339704471579 (
  cons item266313572150594123 (
  cons item267932138392820171 (
  cons item267971389269844331 (
  cons item268450227310419373 (
  cons item269606546243668867 (
  cons item270309706292868509 (nil))))))))))))))))))))))))
end Sieve.Check15b3
