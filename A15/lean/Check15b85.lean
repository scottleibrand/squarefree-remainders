import Extra
namespace Sieve.Check15b85
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr14797 : Nat.Prime 14797 := 
  lucas 2 [2, 2, 3, 3, 3, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr400441 : Nat.Prime 400441 := 
  lucas 7 [2, 2, 2, 3, 5, 47, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr47, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr1972572367 : Nat.Prime 1972572367 := 
  lucas 5 [2, 3, 821, 400441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr821, pr400441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr90738328883 : Nat.Prime 90738328883 := 
  lucas 2 [2, 23, 1972572367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1972572367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1456780731942700091 : Extra.Classified 1456780731942700091 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 31, 14797, 90738328883] ⟨pr5, pr7, pr31, pr14797, pr90738328883, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr86939 : Nat.Prime 86939 := 
  lucas 2 [2, 17, 2557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr25225469 : Nat.Prime 25225469 := 
  lucas 2 [2, 2, 1487, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1487, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4893740987 : Nat.Prime 4893740987 := 
  lucas 2 [2, 97, 25225469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr25225469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1458040959660957707 : Extra.Classified 1458040959660957707 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [23, 149, 86939, 4893740987] ⟨pr23, pr149, pr86939, pr4893740987, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr16087 : Nat.Prime 16087 := 
  lucas 5 [2, 3, 7, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr579133 : Nat.Prime 579133 := 
  lucas 2 [2, 2, 3, 3, 16087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr16087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr10487621 : Nat.Prime 10487621 := 
  lucas 2 [2, 2, 5, 11, 13, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1458271583126517359 : Extra.Classified 1458271583126517359 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 31, 1549, 579133, 10487621] ⟨pr5, pr31, pr1549, pr579133, pr10487621, trivial⟩ (by decide +kernel)⟩
theorem pr4021 : Nat.Prime 4021 := by norm_num
theorem pr7020667 : Nat.Prime 7020667 := 
  lucas 2 [2, 3, 3, 97, 4021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr4021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42124003 : Nat.Prime 42124003 := 
  lucas 2 [2, 3, 7020667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7020667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr11541186343 : Nat.Prime 11541186343 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 7, 1163, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr1163, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1458482904408277183 : Extra.Classified 1458482904408277183 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 42124003, 11541186343] ⟨pr3, pr42124003, pr11541186343, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr622637 : Nat.Prime 622637 := 
  lucas 2 [2, 2, 7, 37, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr10846866301 : Nat.Prime 10846866301 := 
  lucas 2 [2, 2, 3, 5, 5, 19, 379, 5021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr19, pr379, pr5021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2342923121017 : Nat.Prime 2342923121017 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 10846866301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr10846866301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1458790623300663877 : Extra.Classified 1458790623300663877 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [622637, 2342923121017] ⟨pr622637, pr2342923121017, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr161149 : Nat.Prime 161149 := 
  lucas 2 [2, 2, 3, 13, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5507 : Nat.Prime 5507 := by norm_num
theorem pr38858096897 : Nat.Prime 38858096897 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 43, 641, 5507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr43, pr641, pr5507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1459032825447135173 : Extra.Classified 1459032825447135173 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [233, 161149, 38858096897] ⟨pr233, pr161149, pr38858096897, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr205319 : Nat.Prime 205319 := 
  lucas 7 [2, 251, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr251, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr209621 : Nat.Prime 209621 := 
  lucas 2 [2, 2, 5, 47, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr47, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4320288811 : Nat.Prime 4320288811 := 
  lucas 3 [2, 3, 3, 5, 229, 209621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr229, pr209621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1459176487444491817 : Extra.Classified 1459176487444491817 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 47, 205319, 4320288811] ⟨pr5, pr7, pr47, pr205319, pr4320288811, trivial⟩ (by decide +kernel)⟩
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr4987 : Nat.Prime 4987 := by norm_num
theorem pr19949 : Nat.Prime 19949 := 
  lucas 2 [2, 2, 4987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr17395529 : Nat.Prime 17395529 := 
  lucas 3 [2, 2, 2, 109, 19949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr109, pr19949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr487056307332070961 : Nat.Prime 487056307332070961 := 
  lucas 3 [2, 2, 2, 2, 5, 11, 29, 317, 3461, 17395529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr29, pr317, pr3461, pr17395529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1461168921996212899 : Extra.Classified 1461168921996212899 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 487056307332070961] ⟨pr3, pr487056307332070961, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2688767 : Nat.Prime 2688767 := 
  lucas 5 [2, 19, 173, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr173, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr322652041 : Nat.Prime 322652041 := 
  lucas 7 [2, 2, 2, 3, 5, 2688767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2688767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6389 : Nat.Prime 6389 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr13151 : Nat.Prime 13151 := 
  lucas 13 [2, 5, 5, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1512391303 : Nat.Prime 1512391303 := 
  lucas 3 [2, 3, 3, 6389, 13151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6389, pr13151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1463928422110798333 : Extra.Classified 1463928422110798333 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 322652041, 1512391303] ⟨pr3, pr322652041, pr1512391303, trivial⟩ (by decide +kernel)⟩
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr37181 : Nat.Prime 37181 := 
  lucas 2 [2, 2, 5, 11, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74363 : Nat.Prime 74363 := 
  lucas 2 [2, 37181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr701969 : Nat.Prime 701969 := 
  lucas 3 [2, 2, 2, 2, 73, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr73, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr94063847 : Nat.Prime 94063847 := 
  lucas 5 [2, 67, 701969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr701969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1464173152805639173 : Extra.Classified 1464173152805639173 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 17, 1759, 74363, 94063847] ⟨pr7, pr17, pr1759, pr74363, pr94063847, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr155076899 : Nat.Prime 155076899 := 
  lucas 2 [2, 19, 59, 263, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr59, pr263, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16127997497 : Nat.Prime 16127997497 := 
  lucas 3 [2, 2, 2, 13, 155076899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr155076899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr14011 : Nat.Prime 14011 := 
  lucas 2 [2, 3, 5, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84067 : Nat.Prime 84067 := 
  lucas 2 [2, 3, 14011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2522011 : Nat.Prime 2522011 := 
  lucas 2 [2, 3, 5, 84067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr84067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15132067 : Nat.Prime 15132067 := 
  lucas 2 [2, 3, 2522011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2522011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr488099877400872599 : Nat.Prime 488099877400872599 := 
  lucas 7 [2, 15132067, 16127997497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15132067, pr16127997497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1464299632202618821 : Extra.Classified 1464299632202618821 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 488099877400872599] ⟨pr3, pr488099877400872599, trivial⟩ (by decide +kernel)⟩
theorem pr5381 : Nat.Prime 5381 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr30631 : Nat.Prime 30631 := 
  lucas 3 [2, 3, 5, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr2367480894637 : Nat.Prime 2367480894637 := 
  lucas 6 [2, 2, 3, 11, 13, 73, 617, 30631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr73, pr617, pr30631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1465032689814795187 : Extra.Classified 1465032689814795187 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 23, 5381, 2367480894637] ⟨pr5, pr23, pr5381, pr2367480894637, trivial⟩ (by decide +kernel)⟩
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr149257 : Nat.Prime 149257 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr249967 : Nat.Prime 249967 := 
  lucas 3 [2, 3, 3, 3, 3, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24996701 : Nat.Prime 24996701 := 
  lucas 2 [2, 2, 5, 5, 249967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr249967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr299960413 : Nat.Prime 299960413 := 
  lucas 5 [2, 2, 3, 24996701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr24996701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1465764034037873231 : Extra.Classified 1465764034037873231 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 1559, 149257, 299960413] ⟨pr3, pr7, pr1559, pr149257, pr299960413, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr3967 : Nat.Prime 3967 := by norm_num
theorem pr7555151501 : Nat.Prime 7555151501 := 
  lucas 2 [2, 2, 5, 5, 5, 13, 293, 3967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr13, pr293, pr3967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3369597569447 : Nat.Prime 3369597569447 := 
  lucas 5 [2, 223, 7555151501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr7555151501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73308964720888933 : Nat.Prime 73308964720888933 := 
  lucas 2 [2, 2, 3, 7, 7, 37, 3369597569447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr37, pr3369597569447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293235858883555733 : Nat.Prime 293235858883555733 := 
  lucas 2 [2, 2, 73308964720888933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73308964720888933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1466179294417778729 : Extra.Classified 1466179294417778729 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 293235858883555733] ⟨pr5, pr293235858883555733, trivial⟩ (by decide +kernel)⟩
theorem pr25537 : Nat.Prime 25537 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr77383 : Nat.Prime 77383 := 
  lucas 3 [2, 3, 3, 3, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr928597 : Nat.Prime 928597 := 
  lucas 2 [2, 2, 3, 77383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr77383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr20509 : Nat.Prime 20509 := 
  lucas 2 [2, 2, 3, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76178383493 : Nat.Prime 76178383493 := 
  lucas 2 [2, 2, 20509, 928597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr20509, pr928597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3890734758521483 : Nat.Prime 3890734758521483 := 
  lucas 2 [2, 25537, 76178383493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25537, pr76178383493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1466807003962599107 : Extra.Classified 1466807003962599107 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [13, 29, 3890734758521483] ⟨pr13, pr29, pr3890734758521483, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr98639 : Nat.Prime 98639 := 
  lucas 7 [2, 149, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr149, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294141499 : Nat.Prime 294141499 := 
  lucas 3 [2, 3, 7, 71, 98639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr71, pr98639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100315193384957 : Nat.Prime 100315193384957 := 
  lucas 2 [2, 2, 11, 23, 337, 294141499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr23, pr337, pr294141499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1467410648835150997 : Nat.Prime 1467410648835150997 := 
  lucas 2 [2, 2, 3, 23, 53, 100315193384957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr53, pr100315193384957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1467410648835167381 : Extra.Classified 1467410648835167381 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1467410648835150997] ⟨pr1467410648835150997, trivial⟩ (by decide +kernel)⟩
theorem pr10337 : Nat.Prime 10337 := 
  lucas 3 [2, 2, 2, 2, 2, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334777 : Nat.Prime 334777 := 
  lucas 35 [2, 2, 2, 3, 13, 29, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr29, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2460610951 : Nat.Prime 2460610951 := 
  lucas 3 [2, 3, 5, 5, 7, 7, 334777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr7, pr334777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1468000382639107207 : Extra.Classified 1468000382639107207 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 17, 97, 10337, 2460610951] ⟨pr5, pr7, pr17, pr97, pr10337, pr2460610951, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr14759 : Nat.Prime 14759 := 
  lucas 17 [2, 47, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4014449 : Nat.Prime 4014449 := 
  lucas 3 [2, 2, 2, 2, 17, 14759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr14759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8028899 : Nat.Prime 8028899 := 
  lucas 2 [2, 4014449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4014449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16057799 : Nat.Prime 16057799 := 
  lucas 7 [2, 8028899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8028899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr89977 : Nat.Prime 89977 := 
  lucas 5 [2, 2, 2, 3, 23, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr539863 : Nat.Prime 539863 := 
  lucas 3 [2, 3, 89977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92856437 : Nat.Prime 92856437 := 
  lucas 2 [2, 2, 43, 539863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr539863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1468703951184131579 : Extra.Classified 1468703951184131579 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 197, 16057799, 92856437] ⟨pr5, pr197, pr16057799, pr92856437, trivial⟩ (by decide +kernel)⟩
theorem pr20089 : Nat.Prime 20089 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 3, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr12373 : Nat.Prime 12373 := 
  lucas 2 [2, 2, 3, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123731 : Nat.Prime 123731 := 
  lucas 2 [2, 5, 12373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr12373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9629 : Nat.Prime 9629 := by norm_num
theorem pr26210927579 : Nat.Prime 26210927579 := 
  lucas 2 [2, 11, 9629, 123731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr9629, pr123731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr786327827371 : Nat.Prime 786327827371 := 
  lucas 10 [2, 3, 5, 26210927579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr26210927579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1469078194337210279 : Extra.Classified 1469078194337210279 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 20089, 786327827371] ⟨pr3, pr31, pr20089, pr786327827371, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr10181 : Nat.Prime 10181 := 
  lucas 2 [2, 2, 5, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42719 : Nat.Prime 42719 := 
  lucas 19 [2, 13, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3417521 : Nat.Prime 3417521 := 
  lucas 3 [2, 2, 2, 2, 5, 42719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr42719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6835043 : Nat.Prime 6835043 := 
  lucas 2 [2, 3417521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3417521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr144418853854741 : Nat.Prime 144418853854741 := 
  lucas 2 [2, 2, 3, 5, 23, 61, 251, 6835043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr61, pr251, pr6835043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1470328351095118153 : Extra.Classified 1470328351095118153 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [10181, 144418853854741] ⟨pr10181, pr144418853854741, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr31729 : Nat.Prime 31729 := 
  lucas 7 [2, 2, 2, 2, 3, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49843 : Nat.Prime 49843 := 
  lucas 2 [2, 3, 3, 3, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6781 : Nat.Prime 6781 := by norm_num
theorem pr10139561491 : Nat.Prime 10139561491 := 
  lucas 2 [2, 3, 5, 6781, 49843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr6781, pr49843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1470573647870629171 : Extra.Classified 1470573647870629171 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 653, 31729, 10139561491] ⟨pr7, pr653, pr31729, pr10139561491, trivial⟩ (by decide +kernel)⟩
theorem pr55381 : Nat.Prime 55381 := 
  lucas 6 [2, 2, 3, 5, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5573 : Nat.Prime 5573 := by norm_num
theorem pr90093119 : Nat.Prime 90093119 := 
  lucas 7 [2, 59, 137, 5573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr137, pr5573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr180186239 : Nat.Prime 180186239 := 
  lucas 7 [2, 90093119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr90093119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2414495602601 : Nat.Prime 2414495602601 := 
  lucas 3 [2, 2, 2, 5, 5, 67, 180186239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr67, pr180186239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1470888990644109887 : Extra.Classified 1470888990644109887 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 55381, 2414495602601] ⟨pr11, pr55381, pr2414495602601, trivial⟩ (by decide +kernel)⟩
theorem pr1016303 : Nat.Prime 1016303 := 
  lucas 5 [2, 7, 229, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr229, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12195637 : Nat.Prime 12195637 := 
  lucas 5 [2, 2, 3, 1016303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1016303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7333 : Nat.Prime 7333 := by norm_num
theorem pr29333 : Nat.Prime 29333 := 
  lucas 2 [2, 2, 7333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120611136071 : Nat.Prime 120611136071 := 
  lucas 19 [2, 5, 17, 19, 19, 67, 29333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr19, pr19, pr67, pr29333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1470929633679522739 : Extra.Classified 1470929633679522739 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [12195637, 120611136071] ⟨pr12195637, pr120611136071, trivial⟩ (by decide +kernel)⟩
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr173743 : Nat.Prime 173743 := 
  lucas 3 [2, 3, 23, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr259507 : Nat.Prime 259507 := 
  lucas 3 [2, 3, 3, 13, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1038029 : Nat.Prime 1038029 := 
  lucas 2 [2, 2, 259507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr259507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2076059 : Nat.Prime 2076059 := 
  lucas 2 [2, 1038029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1038029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4152119 : Nat.Prime 4152119 := 
  lucas 11 [2, 2076059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2076059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1471344034786490803 : Extra.Classified 1471344034786490803 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [509, 4007, 173743, 4152119] ⟨pr509, pr4007, pr173743, pr4152119, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1456780731942700091, 1458040959660957707, 1458271583126517359, 1458482904408277183, 1458790623300663877, 1459032825447135173, 1459176487444491817, 1461168921996212899, 1463928422110798333, 1464173152805639173, 1464299632202618821, 1465032689814795187, 1465764034037873231, 1466179294417778729, 1466807003962599107, 1467410648835167381, 1468000382639107207, 1468703951184131579, 1469078194337210279, 1470328351095118153, 1470573647870629171, 1470888990644109887, 1470929633679522739, 1471344034786490803]
theorem checked : Safe Extra.Classified entries :=
  cons item1456780731942700091 (
  cons item1458040959660957707 (
  cons item1458271583126517359 (
  cons item1458482904408277183 (
  cons item1458790623300663877 (
  cons item1459032825447135173 (
  cons item1459176487444491817 (
  cons item1461168921996212899 (
  cons item1463928422110798333 (
  cons item1464173152805639173 (
  cons item1464299632202618821 (
  cons item1465032689814795187 (
  cons item1465764034037873231 (
  cons item1466179294417778729 (
  cons item1466807003962599107 (
  cons item1467410648835167381 (
  cons item1468000382639107207 (
  cons item1468703951184131579 (
  cons item1469078194337210279 (
  cons item1470328351095118153 (
  cons item1470573647870629171 (
  cons item1470888990644109887 (
  cons item1470929633679522739 (
  cons item1471344034786490803 (nil))))))))))))))))))))))))
end Sieve.Check15b85
