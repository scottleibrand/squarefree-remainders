import Extra
namespace Sieve.Check15b43
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr57329 : Nat.Prime 57329 := 
  lucas 3 [2, 2, 2, 2, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr114659 : Nat.Prime 114659 := 
  lucas 2 [2, 57329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr57329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr106033 : Nat.Prime 106033 := 
  lucas 5 [2, 2, 2, 2, 3, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3720237150583 : Nat.Prime 3720237150583 := 
  lucas 6 [2, 3, 3, 17, 106033, 114659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr106033, pr114659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr133928537420989 : Nat.Prime 133928537420989 := 
  lucas 6 [2, 2, 3, 3, 3720237150583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3720237150583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr865178351739588941 : Nat.Prime 865178351739588941 := 
  lucas 3 [2, 2, 5, 17, 19, 133928537420989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr19, pr133928537420989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item865178351739588973 : Extra.Classified 865178351739588973 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [865178351739588941] ⟨pr865178351739588941, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr3965317 : Nat.Prime 3965317 := 
  lucas 2 [2, 2, 3, 491, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr491, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr33181 : Nat.Prime 33181 := 
  lucas 6 [2, 2, 3, 5, 7, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43664868761 : Nat.Prime 43664868761 := 
  lucas 3 [2, 2, 2, 5, 167, 197, 33181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr167, pr197, pr33181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item865725232003812209 : Extra.Classified 865725232003812209 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 3965317, 43664868761] ⟨pr5, pr3965317, pr43664868761, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr49033 : Nat.Prime 49033 := 
  lucas 10 [2, 2, 2, 3, 3, 3, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr146097443 : Nat.Prime 146097443 := 
  lucas 2 [2, 199, 331, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr331, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292194887 : Nat.Prime 292194887 := 
  lucas 5 [2, 146097443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr146097443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item866007114049210603 : Extra.Classified 866007114049210603 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 11, 157, 49033, 292194887] ⟨pr5, pr7, pr11, pr157, pr49033, pr292194887, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr11719 : Nat.Prime 11719 := 
  lucas 6 [2, 3, 3, 3, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr49937 : Nat.Prime 49937 := 
  lucas 3 [2, 2, 2, 2, 3121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr29363 : Nat.Prime 29363 := 
  lucas 2 [2, 53, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176179 : Nat.Prime 176179 := 
  lucas 2 [2, 3, 29363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17595701447 : Nat.Prime 17595701447 := 
  lucas 5 [2, 49937, 176179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr49937, pr176179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2111484173641 : Nat.Prime 2111484173641 := 
  lucas 14 [2, 2, 2, 3, 5, 17595701447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17595701447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item866056906081468957 : Extra.Classified 866056906081468957 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 11719, 2111484173641] ⟨pr5, pr7, pr11719, pr2111484173641, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr15575251 : Nat.Prime 15575251 := 
  lucas 3 [2, 3, 5, 5, 5, 19, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr19, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr61057 : Nat.Prime 61057 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr288555383 : Nat.Prime 288555383 := 
  lucas 5 [2, 17, 139, 61057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr139, pr61057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item867404245901843677 : Extra.Classified 867404245901843677 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [193, 15575251, 288555383] ⟨pr193, pr15575251, pr288555383, trivial⟩ (by decide +kernel)⟩
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr356261 : Nat.Prime 356261 := 
  lucas 2 [2, 2, 5, 47, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr47, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr389663 : Nat.Prime 389663 := 
  lucas 5 [2, 7, 13, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr779327 : Nat.Prime 779327 := 
  lucas 5 [2, 389663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr389663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28055773 : Nat.Prime 28055773 := 
  lucas 2 [2, 2, 3, 3, 779327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr779327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1458900197 : Nat.Prime 1458900197 := 
  lucas 2 [2, 2, 13, 28055773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr28055773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item867461486706239357 : Extra.Classified 867461486706239357 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1669, 356261, 1458900197] ⟨pr1669, pr356261, pr1458900197, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr251051 : Nat.Prime 251051 := 
  lucas 11 [2, 5, 5, 5021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr72551 : Nat.Prime 72551 := 
  lucas 13 [2, 5, 5, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2753310451 : Nat.Prime 2753310451 := 
  lucas 10 [2, 3, 5, 5, 11, 23, 72551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr23, pr72551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item867482784252671287 : Extra.Classified 867482784252671287 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 251, 251051, 2753310451] ⟨pr5, pr251, pr251051, pr2753310451, trivial⟩ (by decide +kernel)⟩
theorem pr5479 : Nat.Prime 5479 := by norm_num
theorem pr164371 : Nat.Prime 164371 := 
  lucas 7 [2, 3, 5, 5479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr298693 : Nat.Prime 298693 := 
  lucas 5 [2, 2, 3, 3, 8297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr8297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr13734501527 : Nat.Prime 13734501527 := 
  lucas 5 [2, 83, 277, 298693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr277, pr298693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item869158193940397237 : Extra.Classified 869158193940397237 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 11, 164371, 13734501527] ⟨pr5, pr7, pr11, pr164371, pr13734501527, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr161237 : Nat.Prime 161237 := 
  lucas 2 [2, 2, 173, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr173, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr111317 : Nat.Prime 111317 := 
  lucas 2 [2, 2, 17, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr667903 : Nat.Prime 667903 := 
  lucas 3 [2, 3, 111317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr111317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr146938661 : Nat.Prime 146938661 := 
  lucas 2 [2, 2, 5, 11, 667903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr667903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8816319661 : Nat.Prime 8816319661 := 
  lucas 2 [2, 2, 3, 5, 146938661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr146938661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51174609594503653 : Nat.Prime 51174609594503653 := 
  lucas 6 [2, 2, 3, 3, 161237, 8816319661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr161237, pr8816319661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item869968363106564149 : Extra.Classified 869968363106564149 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [17, 51174609594503653] ⟨pr17, pr51174609594503653, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr9043 : Nat.Prime 9043 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr14884889 : Nat.Prime 14884889 := 
  lucas 3 [2, 2, 2, 29, 83, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr83, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr297697781 : Nat.Prime 297697781 := 
  lucas 2 [2, 2, 5, 14884889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr14884889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14289493489 : Nat.Prime 14289493489 := 
  lucas 11 [2, 2, 2, 2, 3, 297697781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr297697781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item870812836156105049 : Extra.Classified 870812836156105049 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [23, 293, 9043, 14289493489] ⟨pr23, pr293, pr9043, pr14289493489, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr7933 : Nat.Prime 7933 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr34403 : Nat.Prime 34403 := 
  lucas 2 [2, 103, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr84902200417 : Nat.Prime 84902200417 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 11, 19, 41, 34403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr19, pr41, pr34403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item872220256900939003 : Extra.Classified 872220256900939003 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 37, 7933, 84902200417] ⟨pr5, pr7, pr37, pr7933, pr84902200417, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr944393 : Nat.Prime 944393 := 
  lucas 3 [2, 2, 2, 97, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr97, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr142089593209 : Nat.Prime 142089593209 := 
  lucas 13 [2, 2, 2, 3, 6269, 944393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr6269, pr944393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr374832346885343 : Nat.Prime 374832346885343 := 
  lucas 5 [2, 1319, 142089593209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1319, pr142089593209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item872984535895972039 : Extra.Classified 872984535895972039 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [17, 137, 374832346885343] ⟨pr17, pr137, pr374832346885343, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr183697 : Nat.Prime 183697 := 
  lucas 5 [2, 2, 2, 2, 3, 43, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr43, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1836971 : Nat.Prime 1836971 := 
  lucas 2 [2, 5, 183697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr183697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr124914029 : Nat.Prime 124914029 := 
  lucas 2 [2, 2, 17, 1836971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr1836971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9791 : Nat.Prime 9791 := by norm_num
theorem pr1027347936668761 : Nat.Prime 1027347936668761 := 
  lucas 13 [2, 2, 2, 3, 5, 7, 9791, 124914029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr9791, pr124914029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr873245746168446851 : Nat.Prime 873245746168446851 := 
  lucas 2 [2, 5, 5, 17, 1027347936668761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr1027347936668761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item873245746168448899 : Extra.Classified 873245746168448899 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [873245746168446851] ⟨pr873245746168446851, trivial⟩ (by decide +kernel)⟩
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr20393 : Nat.Prime 20393 := 
  lucas 3 [2, 2, 2, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1404643 : Nat.Prime 1404643 := 
  lucas 2 [2, 3, 17, 47, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr47, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2807198700503 : Nat.Prime 2807198700503 := 
  lucas 5 [2, 7, 7, 20393, 1404643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr20393, pr1404643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr336863844060361 : Nat.Prime 336863844060361 := 
  lucas 22 [2, 2, 2, 3, 5, 2807198700503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2807198700503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item873487947648516329 : Extra.Classified 873487947648516329 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [2593, 336863844060361] ⟨pr2593, pr336863844060361, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr6263 : Nat.Prime 6263 := by norm_num
theorem pr37579 : Nat.Prime 37579 := 
  lucas 2 [2, 3, 6263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr450949 : Nat.Prime 450949 := 
  lucas 2 [2, 2, 3, 37579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8219 : Nat.Prime 8219 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr21352963 : Nat.Prime 21352963 := 
  lucas 2 [2, 3, 433, 8219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr433, pr8219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item874177599459661807 : Extra.Classified 874177599459661807 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 67, 271, 450949, 21352963] ⟨pr5, pr67, pr271, pr450949, pr21352963, trivial⟩ (by decide +kernel)⟩
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr6977 : Nat.Prime 6977 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4303762451 : Nat.Prime 4303762451 := 
  lucas 2 [2, 5, 5, 13, 13, 73, 6977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr13, pr73, pr6977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr291489251602982137 : Nat.Prime 291489251602982137 := 
  lucas 14 [2, 2, 2, 3, 11, 151, 1699, 4303762451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr151, pr1699, pr4303762451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item874467754808950507 : Extra.Classified 874467754808950507 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 291489251602982137] ⟨pr3, pr291489251602982137, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr19853 : Nat.Prime 19853 := 
  lucas 2 [2, 2, 7, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16676521 : Nat.Prime 16676521 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 19853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr19853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35423 : Nat.Prime 35423 := 
  lucas 5 [2, 89, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8270253647363 : Nat.Prime 8270253647363 := 
  lucas 2 [2, 7, 35423, 16676521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr35423, pr16676521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr291642224620608833 : Nat.Prime 291642224620608833 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 29, 8270253647363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr29, pr8270253647363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item874926673861826531 : Extra.Classified 874926673861826531 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 291642224620608833] ⟨pr3, pr291642224620608833, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr9439 : Nat.Prime 9439 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr58699 : Nat.Prime 58699 := 
  lucas 2 [2, 3, 3, 3, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118219 : Nat.Prime 118219 := 
  lucas 2 [2, 3, 17, 19, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item875019879770280689 : Extra.Classified 875019879770280689 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 61, 73, 9439, 58699, 118219] ⟨pr3, pr61, pr73, pr9439, pr58699, pr118219, trivial⟩ (by decide +kernel)⟩
theorem pr54559 : Nat.Prime 54559 := 
  lucas 3 [2, 3, 3, 7, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26406557 : Nat.Prime 26406557 := 
  lucas 2 [2, 2, 11, 11, 54559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr54559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr109751 : Nat.Prime 109751 := 
  lucas 11 [2, 5, 5, 5, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr219503 : Nat.Prime 219503 := 
  lucas 5 [2, 109751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr946935943 : Nat.Prime 946935943 := 
  lucas 5 [2, 3, 719, 219503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr719, pr219503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item875186128396239041 : Extra.Classified 875186128396239041 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 26406557, 946935943] ⟨pr5, pr7, pr26406557, pr946935943, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr29383 : Nat.Prime 29383 := 
  lucas 6 [2, 3, 59, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4409 : Nat.Prime 4409 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr63847522621 : Nat.Prime 63847522621 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 7, 1277, 4409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr1277, pr4409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item876106830599717683 : Extra.Classified 876106830599717683 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [467, 29383, 63847522621] ⟨pr467, pr29383, pr63847522621, trivial⟩ (by decide +kernel)⟩
theorem pr10139 : Nat.Prime 10139 := 
  lucas 2 [2, 37, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17659263390721 : Nat.Prime 17659263390721 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 97, 167, 10139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr97, pr167, pr10139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item876305627237748199 : Extra.Classified 876305627237748199 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 139, 17659263390721] ⟨pr3, pr7, pr17, pr139, pr17659263390721, trivial⟩ (by decide +kernel)⟩
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr1666043 : Nat.Prime 1666043 := 
  lucas 2 [2, 7, 59, 2017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr2017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr15042291707 : Nat.Prime 15042291707 := 
  lucas 2 [2, 13, 29, 61, 359, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr29, pr61, pr359, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item877138668084197227 : Extra.Classified 877138668084197227 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 1666043, 15042291707] ⟨pr5, pr7, pr1666043, pr15042291707, trivial⟩ (by decide +kernel)⟩
theorem pr5501 : Nat.Prime 5501 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr206477 : Nat.Prime 206477 := 
  lucas 2 [2, 2, 41, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40824219487 : Nat.Prime 40824219487 := 
  lucas 3 [2, 3, 31, 1063, 206477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr1063, pr206477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr734835950767 : Nat.Prime 734835950767 := 
  lucas 5 [2, 3, 3, 40824219487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr40824219487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item877186166641730941 : Extra.Classified 877186166641730941 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 31, 5501, 734835950767] ⟨pr7, pr31, pr5501, pr734835950767, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr229217 : Nat.Prime 229217 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 19, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr19, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1435079209 : Nat.Prime 1435079209 := 
  lucas 13 [2, 2, 2, 3, 17, 17, 113, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr17, pr113, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item877295117648626499 : Extra.Classified 877295117648626499 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 127, 229217, 1435079209] ⟨pr3, pr7, pr127, pr229217, pr1435079209, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [865178351739588973, 865725232003812209, 866007114049210603, 866056906081468957, 867404245901843677, 867461486706239357, 867482784252671287, 869158193940397237, 869968363106564149, 870812836156105049, 872220256900939003, 872984535895972039, 873245746168448899, 873487947648516329, 874177599459661807, 874467754808950507, 874926673861826531, 875019879770280689, 875186128396239041, 876106830599717683, 876305627237748199, 877138668084197227, 877186166641730941, 877295117648626499]
theorem checked : Safe Extra.Classified entries :=
  cons item865178351739588973 (
  cons item865725232003812209 (
  cons item866007114049210603 (
  cons item866056906081468957 (
  cons item867404245901843677 (
  cons item867461486706239357 (
  cons item867482784252671287 (
  cons item869158193940397237 (
  cons item869968363106564149 (
  cons item870812836156105049 (
  cons item872220256900939003 (
  cons item872984535895972039 (
  cons item873245746168448899 (
  cons item873487947648516329 (
  cons item874177599459661807 (
  cons item874467754808950507 (
  cons item874926673861826531 (
  cons item875019879770280689 (
  cons item875186128396239041 (
  cons item876106830599717683 (
  cons item876305627237748199 (
  cons item877138668084197227 (
  cons item877186166641730941 (
  cons item877295117648626499 (nil))))))))))))))))))))))))
end Sieve.Check15b43
