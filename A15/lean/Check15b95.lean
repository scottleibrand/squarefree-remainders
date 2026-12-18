import Extra
namespace Sieve.Check15b95
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr378977 : Nat.Prime 378977 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2887 : Nat.Prime 2887 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr120901376047 : Nat.Prime 120901376047 := 
  lucas 5 [2, 3, 11, 11, 37, 1559, 2887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr37, pr1559, pr2887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1603659427655753549 : Extra.Classified 1603659427655753549 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 378977, 120901376047] ⟨pr5, pr7, pr378977, pr120901376047, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr32141 : Nat.Prime 32141 := 
  lucas 2 [2, 2, 5, 1607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr64877 : Nat.Prime 64877 := 
  lucas 3 [2, 2, 7, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2465327 : Nat.Prime 2465327 := 
  lucas 5 [2, 19, 64877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr64877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr165924529274059 : Nat.Prime 165924529274059 := 
  lucas 2 [2, 3, 349, 32141, 2465327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr349, pr32141, pr2465327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1603992424492344737 : Extra.Classified 1603992424492344737 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 1381, 165924529274059] ⟨pr7, pr1381, pr165924529274059, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr4157 : Nat.Prime 4157 := by norm_num
theorem pr282677 : Nat.Prime 282677 := 
  lucas 2 [2, 2, 17, 4157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr4157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3957479 : Nat.Prime 3957479 := 
  lucas 7 [2, 7, 282677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr282677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr20147 : Nat.Prime 20147 := 
  lucas 6 [2, 7, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76392340799842387 : Nat.Prime 76392340799842387 := 
  lucas 3 [2, 3, 3, 3, 11, 1613, 20147, 3957479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr1613, pr20147, pr3957479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1604239156796690191 : Extra.Classified 1604239156796690191 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 76392340799842387] ⟨pr3, pr7, pr76392340799842387, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr12936071 : Nat.Prime 12936071 := 
  lucas 7 [2, 5, 7, 181, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr181, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr567871 : Nat.Prime 567871 := 
  lucas 3 [2, 3, 5, 23, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68144521 : Nat.Prime 68144521 := 
  lucas 47 [2, 2, 2, 3, 5, 567871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr567871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1908046589 : Nat.Prime 1908046589 := 
  lucas 2 [2, 2, 7, 68144521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr68144521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1604370699529768237 : Extra.Classified 1604370699529768237 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 13, 12936071, 1908046589] ⟨pr5, pr13, pr12936071, pr1908046589, trivial⟩ (by decide +kernel)⟩
theorem pr3203 : Nat.Prime 3203 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr48193 : Nat.Prime 48193 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr17893445186233 : Nat.Prime 17893445186233 := 
  lucas 13 [2, 2, 2, 3, 3, 7, 11, 193, 347, 48193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr11, pr193, pr347, pr48193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71573780744933 : Nat.Prime 71573780744933 := 
  lucas 2 [2, 2, 17893445186233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17893445186233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1604755738082142857 : Extra.Classified 1604755738082142857 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 3203, 71573780744933] ⟨pr7, pr3203, pr71573780744933, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr30689 : Nat.Prime 30689 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61379 : Nat.Prime 61379 := 
  lucas 2 [2, 30689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr30689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr797917 : Nat.Prime 797917 := 
  lucas 2 [2, 2, 3, 7, 7, 23, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr23, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23953646581891129 : Nat.Prime 23953646581891129 := 
  lucas 14 [2, 2, 2, 3, 3, 6793, 61379, 797917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr6793, pr61379, pr797917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1604894320986705659 : Extra.Classified 1604894320986705659 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [67, 23953646581891129] ⟨pr67, pr23953646581891129, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr238801 : Nat.Prime 238801 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1703809 : Nat.Prime 1703809 := 
  lucas 22 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr172456139363 : Nat.Prime 172456139363 := 
  lucas 2 [2, 13, 17, 229, 1703809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr229, pr1703809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1606125242904926773 : Extra.Classified 1606125242904926773 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 13, 238801, 172456139363] ⟨pr3, pr13, pr238801, pr172456139363, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr5987 : Nat.Prime 5987 := by norm_num
theorem pr35923 : Nat.Prime 35923 := 
  lucas 2 [2, 3, 5987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359231 : Nat.Prime 359231 := 
  lucas 11 [2, 5, 35923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr35923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919013720490923 : Nat.Prime 919013720490923 := 
  lucas 2 [2, 7, 23, 71, 317, 353, 359231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr71, pr317, pr353, pr359231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1607354997138624329 : Extra.Classified 1607354997138624329 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [3, 11, 53, 919013720490923] ⟨pr3, pr11, pr53, pr919013720490923, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr364853 : Nat.Prime 364853 := 
  lucas 2 [2, 2, 53, 1721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr1721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4378237 : Nat.Prime 4378237 := 
  lucas 2 [2, 2, 3, 364853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr364853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr3581 : Nat.Prime 3581 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5010022676092957 : Nat.Prime 5010022676092957 := 
  lucas 5 [2, 2, 3, 31, 859, 3581, 4378237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr859, pr3581, pr4378237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1608217279025840221 : Extra.Classified 1608217279025840221 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 107, 5010022676092957] ⟨pr3, pr107, pr5010022676092957, trivial⟩ (by decide +kernel)⟩
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr9161 : Nat.Prime 9161 := by norm_num
theorem pr439729 : Nat.Prime 439729 := 
  lucas 7 [2, 2, 2, 2, 3, 9161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr9161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr29411 : Nat.Prime 29411 := 
  lucas 2 [2, 5, 17, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4764583 : Nat.Prime 4764583 := 
  lucas 5 [2, 3, 3, 3, 3, 29411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr29411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33522005088113 : Nat.Prime 33522005088113 := 
  lucas 3 [2, 2, 2, 2, 439729, 4764583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr439729, pr4764583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1608754546183633031 : Extra.Classified 1608754546183633031 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 941, 33522005088113] ⟨pr3, pr17, pr941, pr33522005088113, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr6917 : Nat.Prime 6917 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr130643 : Nat.Prime 130643 := 
  lucas 2 [2, 83, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr693701 : Nat.Prime 693701 := 
  lucas 3 [2, 2, 5, 5, 7, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1609170675258743741 : Extra.Classified 1609170675258743741 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 151, 6917, 130643, 693701] ⟨pr17, pr151, pr6917, pr130643, pr693701, trivial⟩ (by decide +kernel)⟩
theorem pr14851 : Nat.Prime 14851 := 
  lucas 2 [2, 3, 3, 3, 5, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr15373 : Nat.Prime 15373 := 
  lucas 2 [2, 2, 3, 3, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61493 : Nat.Prime 61493 := 
  lucas 2 [2, 2, 15373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13191109403 : Nat.Prime 13191109403 := 
  lucas 2 [2, 283, 379, 61493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr283, pr379, pr61493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21686183858533 : Nat.Prime 21686183858533 := 
  lucas 5 [2, 2, 3, 137, 13191109403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr137, pr13191109403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1610307582415367917 : Extra.Classified 1610307582415367917 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 14851, 21686183858533] ⟨pr5, pr14851, pr21686183858533, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr140473 : Nat.Prime 140473 := 
  lucas 13 [2, 2, 2, 3, 3, 1951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2247569 : Nat.Prime 2247569 := 
  lucas 3 [2, 2, 2, 2, 140473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr140473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr7507 : Nat.Prime 7507 := by norm_num
theorem pr94362991 : Nat.Prime 94362991 := 
  lucas 3 [2, 3, 5, 419, 7507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr419, pr7507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1611651645890161537 : Extra.Classified 1611651645890161537 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 149, 2247569, 94362991] ⟨pr3, pr17, pr149, pr2247569, pr94362991, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr109001 : Nat.Prime 109001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8837 : Nat.Prime 8837 := by norm_num
theorem pr123719 : Nat.Prime 123719 := 
  lucas 7 [2, 7, 8837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr8837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr27847 : Nat.Prime 27847 := 
  lucas 6 [2, 3, 3, 7, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119575019 : Nat.Prime 119575019 := 
  lucas 2 [2, 19, 113, 27847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr113, pr27847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1612528287248832853 : Extra.Classified 1612528287248832853 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [109001, 123719, 119575019] ⟨pr109001, pr123719, pr119575019, trivial⟩ (by decide +kernel)⟩
theorem pr1531 : Nat.Prime 1531 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr70373 : Nat.Prime 70373 := 
  lucas 2 [2, 2, 73, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr29633 : Nat.Prime 29633 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17246407 : Nat.Prime 17246407 := 
  lucas 3 [2, 3, 97, 29633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr29633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr482899397 : Nat.Prime 482899397 := 
  lucas 2 [2, 2, 7, 17246407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17246407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1612870925000009357 : Extra.Classified 1612870925000009357 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [31, 1531, 70373, 482899397] ⟨pr31, pr1531, pr70373, pr482899397, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr13831 : Nat.Prime 13831 := 
  lucas 6 [2, 3, 5, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8443 : Nat.Prime 8443 := by norm_num
theorem pr84431 : Nat.Prime 84431 := 
  lucas 7 [2, 5, 8443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr8443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1613409354128523071 : Extra.Classified 1613409354128523071 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 163, 877, 1933, 13831, 84431] ⟨pr5, pr163, pr877, pr1933, pr13831, pr84431, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr15859 : Nat.Prime 15859 := 
  lucas 2 [2, 3, 3, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr740435300351 : Nat.Prime 740435300351 := 
  lucas 13 [2, 5, 5, 239, 3907, 15859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr239, pr3907, pr15859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22213059010531 : Nat.Prime 22213059010531 := 
  lucas 2 [2, 3, 5, 740435300351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr740435300351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7952275125770099 : Nat.Prime 7952275125770099 := 
  lucas 2 [2, 179, 22213059010531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr22213059010531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1614311850531346481 : Extra.Classified 1614311850531346481 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 29, 7952275125770099] ⟨pr7, pr29, pr7952275125770099, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr15727 : Nat.Prime 15727 := 
  lucas 3 [2, 3, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr566173 : Nat.Prime 566173 := 
  lucas 2 [2, 2, 3, 3, 15727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr15727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260439581 : Nat.Prime 260439581 := 
  lucas 2 [2, 2, 5, 23, 566173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr566173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2112685881073 : Nat.Prime 2112685881073 := 
  lucas 10 [2, 2, 2, 2, 3, 13, 13, 260439581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr13, pr260439581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr538430672906740489 : Nat.Prime 538430672906740489 := 
  lucas 31 [2, 2, 2, 3, 7, 37, 41, 2112685881073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr37, pr41, pr2112685881073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1615292018720221979 : Extra.Classified 1615292018720221979 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 538430672906740489] ⟨pr3, pr538430672906740489, trivial⟩ (by decide +kernel)⟩
theorem pr12391 : Nat.Prime 12391 := 
  lucas 26 [2, 3, 5, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr77641 : Nat.Prime 77641 := 
  lucas 13 [2, 2, 2, 3, 5, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7577 : Nat.Prime 7577 := by norm_num
theorem pr24003937 : Nat.Prime 24003937 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 3, 11, 7577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr7577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18636896726171 : Nat.Prime 18636896726171 := 
  lucas 6 [2, 5, 77641, 24003937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr77641, pr24003937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1616508511337894539 : Extra.Classified 1616508511337894539 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 12391, 18636896726171] ⟨pr7, pr12391, pr18636896726171, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr14713 : Nat.Prime 14713 := 
  lucas 5 [2, 2, 2, 3, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr2892134411 : Nat.Prime 2892134411 := 
  lucas 2 [2, 5, 11, 1787, 14713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr1787, pr14713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr6016218001762201 : Nat.Prime 6016218001762201 := 
  lucas 22 [2, 2, 2, 3, 5, 5, 3467, 2892134411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr3467, pr2892134411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1618362642474032071 : Extra.Classified 1618362642474032071 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [269, 6016218001762201] ⟨pr269, pr6016218001762201, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr12821 : Nat.Prime 12821 := 
  lucas 2 [2, 2, 5, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25643 : Nat.Prime 25643 := 
  lucas 2 [2, 12821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359003 : Nat.Prime 359003 := 
  lucas 2 [2, 7, 25643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr25643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr718007 : Nat.Prime 718007 := 
  lucas 5 [2, 359003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr359003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15581 : Nat.Prime 15581 := 
  lucas 2 [2, 2, 5, 19, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93487 : Nat.Prime 93487 := 
  lucas 6 [2, 3, 15581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr15581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3739481 : Nat.Prime 3739481 := 
  lucas 6 [2, 2, 2, 5, 93487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr93487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1618370482813244129 : Extra.Classified 1618370482813244129 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 331, 607, 718007, 3739481] ⟨pr3, pr331, pr607, pr718007, pr3739481, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr116047 : Nat.Prime 116047 := 
  lucas 5 [2, 3, 3, 3, 7, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103681 : Nat.Prime 103681 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2280983 : Nat.Prime 2280983 := 
  lucas 5 [2, 11, 103681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr103681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr944326963 : Nat.Prime 944326963 := 
  lucas 2 [2, 3, 3, 23, 2280983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr2280983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1619795264003432849 : Extra.Classified 1619795264003432849 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 13, 379, 116047, 944326963] ⟨pr3, pr13, pr379, pr116047, pr944326963, trivial⟩ (by decide +kernel)⟩
theorem pr3637 : Nat.Prime 3637 := by norm_num
theorem pr58193 : Nat.Prime 58193 := 
  lucas 3 [2, 2, 2, 2, 3637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26681 : Nat.Prime 26681 := 
  lucas 6 [2, 2, 2, 5, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160087 : Nat.Prime 160087 := 
  lucas 3 [2, 3, 26681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr26681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr3409663 : Nat.Prime 3409663 := 
  lucas 3 [2, 3, 47, 107, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr107, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1619975497674061091 : Extra.Classified 1619975497674061091 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 58193, 160087, 3409663] ⟨pr3, pr17, pr58193, pr160087, pr3409663, trivial⟩ (by decide +kernel)⟩
theorem pr91801 : Nat.Prime 91801 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 5, 5, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr5, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr52631 : Nat.Prime 52631 := 
  lucas 13 [2, 5, 19, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8664536269 : Nat.Prime 8664536269 := 
  lucas 2 [2, 2, 3, 3, 17, 269, 52631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr269, pr52631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1620256472540069449 : Extra.Classified 1620256472540069449 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 97, 91801, 8664536269] ⟨pr3, pr7, pr97, pr91801, pr8664536269, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1603659427655753549, 1603992424492344737, 1604239156796690191, 1604370699529768237, 1604755738082142857, 1604894320986705659, 1606125242904926773, 1607354997138624329, 1608217279025840221, 1608754546183633031, 1609170675258743741, 1610307582415367917, 1611651645890161537, 1612528287248832853, 1612870925000009357, 1613409354128523071, 1614311850531346481, 1615292018720221979, 1616508511337894539, 1618362642474032071, 1618370482813244129, 1619795264003432849, 1619975497674061091, 1620256472540069449]
theorem checked : Safe Extra.Classified entries :=
  cons item1603659427655753549 (
  cons item1603992424492344737 (
  cons item1604239156796690191 (
  cons item1604370699529768237 (
  cons item1604755738082142857 (
  cons item1604894320986705659 (
  cons item1606125242904926773 (
  cons item1607354997138624329 (
  cons item1608217279025840221 (
  cons item1608754546183633031 (
  cons item1609170675258743741 (
  cons item1610307582415367917 (
  cons item1611651645890161537 (
  cons item1612528287248832853 (
  cons item1612870925000009357 (
  cons item1613409354128523071 (
  cons item1614311850531346481 (
  cons item1615292018720221979 (
  cons item1616508511337894539 (
  cons item1618362642474032071 (
  cons item1618370482813244129 (
  cons item1619795264003432849 (
  cons item1619975497674061091 (
  cons item1620256472540069449 (nil))))))))))))))))))))))))
end Sieve.Check15b95
