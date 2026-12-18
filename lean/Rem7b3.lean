import Basic
namespace Sieve.Rem7b3
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item9276726562706887 : PrimeCert.Good 11 9276726562706887 :=
  composite 1783 (by decide +kernel)
theorem item9320122671282403 : PrimeCert.Good 11 9320122671282403 :=
  composite 51721 (by decide +kernel)
theorem item9328979727217627 : PrimeCert.Good 11 9328979727217627 :=
  composite 41 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr22717 : Nat.Prime 22717 := 
  lucas 2 [2, 2, 3, 3, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr48731 : Nat.Prime 48731 := 
  lucas 6 [2, 5, 11, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr435947527 : Nat.Prime 435947527 := 
  lucas 7 [2, 3, 3, 7, 71, 48731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr71, pr48731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9329021612549179 : PrimeCert.Good 11 9329021612549179 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 157, 22717, 435947527] ⟨pr2, pr3, pr157, pr22717, pr435947527, trivial⟩ (by decide +kernel)⟩
theorem item9333266423806735 : PrimeCert.Good 11 9333266423806735 :=
  composite 5 (by decide +kernel)
theorem item9510163794641239 : PrimeCert.Good 11 9510163794641239 :=
  composite 71 (by decide +kernel)
theorem item9574507234880683 : PrimeCert.Good 11 9574507234880683 :=
  composite 1550831 (by decide +kernel)
theorem item9644560591195231 : PrimeCert.Good 11 9644560591195231 :=
  composite 13 (by decide +kernel)
theorem item9659549498323579 : PrimeCert.Good 11 9659549498323579 :=
  composite 677 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr286613 : Nat.Prime 286613 := 
  lucas 2 [2, 2, 79, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr21157 : Nat.Prime 21157 := 
  lucas 2 [2, 2, 3, 41, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155503951 : Nat.Prime 155503951 := 
  lucas 3 [2, 3, 5, 5, 7, 7, 21157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr7, pr21157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9671571498028003 : PrimeCert.Good 11 9671571498028003 :=
  fun _ => ⟨5, by decide, by decide, success [7, 31, 286613, 155503951] ⟨pr7, pr31, pr286613, pr155503951, trivial⟩ (by decide +kernel)⟩
theorem item9697647833930851 : PrimeCert.Good 11 9697647833930851 :=
  composite 50159 (by decide +kernel)
theorem item9792323439916903 : PrimeCert.Good 11 9792323439916903 :=
  composite 163358929 (by decide +kernel)
theorem item9814150131770779 : PrimeCert.Good 11 9814150131770779 :=
  composite 6151 (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1031489 : Nat.Prime 1031489 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 71, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr71, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2062979 : Nat.Prime 2062979 := 
  lucas 2 [2, 1031489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1031489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr19889 : Nat.Prime 19889 := 
  lucas 3 [2, 2, 2, 2, 11, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38814937507127 : Nat.Prime 38814937507127 := 
  lucas 5 [2, 11, 43, 19889, 2062979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr43, pr19889, pr2062979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9820179189305179 : PrimeCert.Good 11 9820179189305179 :=
  fun _ => ⟨11, by decide, by decide, success [11, 23, 38814937507127] ⟨pr11, pr23, pr38814937507127, trivial⟩ (by decide +kernel)⟩
theorem item9957573824560639 : PrimeCert.Good 11 9957573824560639 :=
  composite 307 (by decide +kernel)
theorem item9975878654705251 : PrimeCert.Good 11 9975878654705251 :=
  composite 79 (by decide +kernel)
theorem item9993388181811883 : PrimeCert.Good 11 9993388181811883 :=
  composite 73 (by decide +kernel)
theorem item10001068094367583 : PrimeCert.Good 11 10001068094367583 :=
  composite 43 (by decide +kernel)
theorem item10015339577730379 : PrimeCert.Good 11 10015339577730379 :=
  composite 49663 (by decide +kernel)
theorem item10073906029020607 : PrimeCert.Good 11 10073906029020607 :=
  composite 83 (by decide +kernel)
theorem item10182742134085879 : PrimeCert.Good 11 10182742134085879 :=
  composite 883 (by decide +kernel)
theorem item10305656838118051 : PrimeCert.Good 11 10305656838118051 :=
  composite 1243747 (by decide +kernel)
theorem item10307272403698783 : PrimeCert.Good 11 10307272403698783 :=
  composite 13901 (by decide +kernel)
theorem item10310488093997683 : PrimeCert.Good 11 10310488093997683 :=
  composite 109 (by decide +kernel)
theorem item10316276917301779 : PrimeCert.Good 11 10316276917301779 :=
  composite 12743 (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr836317 : Nat.Prime 836317 := 
  lucas 2 [2, 2, 3, 3, 13, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr155346101 : Nat.Prime 155346101 := 
  lucas 10 [2, 2, 5, 5, 7, 13, 43, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr13, pr43, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr310692203 : Nat.Prime 310692203 := 
  lucas 2 [2, 155346101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr155346101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6213844061 : Nat.Prime 6213844061 := 
  lucas 2 [2, 2, 5, 310692203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr310692203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12427688123 : Nat.Prime 12427688123 := 
  lucas 2 [2, 6213844061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6213844061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item10393486847963503 : PrimeCert.Good 11 10393486847963503 :=
  fun _ => ⟨9, by decide, by decide, success [836317, 12427688123] ⟨pr836317, pr12427688123, trivial⟩ (by decide +kernel)⟩
theorem item10431587869038907 : PrimeCert.Good 11 10431587869038907 :=
  composite 29 (by decide +kernel)
theorem item10495923990787123 : PrimeCert.Good 11 10495923990787123 :=
  composite 7 (by decide +kernel)
theorem item10496825313124831 : PrimeCert.Good 11 10496825313124831 :=
  composite 23 (by decide +kernel)
theorem item10690896242854951 : PrimeCert.Good 11 10690896242854951 :=
  composite 17 (by decide +kernel)
theorem item10694148911320723 : PrimeCert.Good 11 10694148911320723 :=
  composite 2549 (by decide +kernel)
theorem item10721005550255779 : PrimeCert.Good 11 10721005550255779 :=
  composite 12161 (by decide +kernel)
theorem item10728439062204427 : PrimeCert.Good 11 10728439062204427 :=
  composite 53 (by decide +kernel)
theorem item10735052220424627 : PrimeCert.Good 11 10735052220424627 :=
  composite 1609 (by decide +kernel)
theorem item10823798900789107 : PrimeCert.Good 11 10823798900789107 :=
  composite 6079 (by decide +kernel)
theorem item11030097115260007 : PrimeCert.Good 11 11030097115260007 :=
  composite 101 (by decide +kernel)
theorem item11086850696681131 : PrimeCert.Good 11 11086850696681131 :=
  composite 24284287 (by decide +kernel)
theorem item11236835670318007 : PrimeCert.Good 11 11236835670318007 :=
  composite 179 (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr65881 : Nat.Prime 65881 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 5, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1976431 : Nat.Prime 1976431 := 
  lucas 3 [2, 3, 5, 65881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr65881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr379902623 : Nat.Prime 379902623 := 
  lucas 5 [2, 11, 53, 167, 1951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr167, pr1951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item11262769816177951 : PrimeCert.Good 11 11262769816177951 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 1976431, 379902623] ⟨pr3, pr5, pr1976431, pr379902623, trivial⟩ (by decide +kernel)⟩
theorem item11274613978163551 : PrimeCert.Good 11 11274613978163551 :=
  composite 37 (by decide +kernel)
theorem item11285221622554303 : PrimeCert.Good 11 11285221622554303 :=
  composite 103 (by decide +kernel)
theorem item11311051223426623 : PrimeCert.Good 11 11311051223426623 :=
  composite 397013 (by decide +kernel)
theorem item11349322263143827 : PrimeCert.Good 11 11349322263143827 :=
  composite 157 (by decide +kernel)
theorem item11357239664068927 : PrimeCert.Good 11 11357239664068927 :=
  composite 169769 (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1503713 : Nat.Prime 1503713 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 7, 7, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr7, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr22027 : Nat.Prime 22027 := 
  lucas 3 [2, 3, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr171559 : Nat.Prime 171559 := 
  lucas 6 [2, 3, 3, 3, 3, 3, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11364852613870619 : Nat.Prime 11364852613870619 := 
  lucas 2 [2, 22027, 171559, 1503713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22027, pr171559, pr1503713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item11364852613871131 : PrimeCert.Good 11 11364852613871131 :=
  fun _ => ⟨9, by decide, by decide, success [11364852613870619] ⟨pr11364852613870619, trivial⟩ (by decide +kernel)⟩
theorem item11373815577071851 : PrimeCert.Good 11 11373815577071851 :=
  composite 107 (by decide +kernel)
theorem item11388434106293287 : PrimeCert.Good 11 11388434106293287 :=
  composite 1049 (by decide +kernel)
theorem item11393118049815223 : PrimeCert.Good 11 11393118049815223 :=
  composite 2582761 (by decide +kernel)
theorem item11398341802228999 : PrimeCert.Good 11 11398341802228999 :=
  composite 241 (by decide +kernel)
theorem item11401040163964651 : PrimeCert.Good 11 11401040163964651 :=
  composite 6689 (by decide +kernel)
theorem item11456763925516207 : PrimeCert.Good 11 11456763925516207 :=
  composite 269 (by decide +kernel)
theorem item11513727359546407 : PrimeCert.Good 11 11513727359546407 :=
  composite 23 (by decide +kernel)
theorem item11540214463129423 : PrimeCert.Good 11 11540214463129423 :=
  composite 509 (by decide +kernel)
theorem item11561564876481979 : PrimeCert.Good 11 11561564876481979 :=
  composite 199 (by decide +kernel)
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1133653 : Nat.Prime 1133653 := 
  lucas 5 [2, 2, 3, 13, 13, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr133580600297 : Nat.Prime 133580600297 := 
  lucas 5 [2, 2, 2, 11, 13, 103, 1133653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr103, pr1133653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item11708873938433239 : PrimeCert.Good 11 11708873938433239 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 2087, 133580600297] ⟨pr2, pr3, pr7, pr2087, pr133580600297, trivial⟩ (by decide +kernel)⟩
theorem item11861613080405827 : PrimeCert.Good 11 11861613080405827 :=
  composite 11863 (by decide +kernel)
theorem item11872869760096027 : PrimeCert.Good 11 11872869760096027 :=
  composite 79782611 (by decide +kernel)
theorem item11950995305004127 : PrimeCert.Good 11 11950995305004127 :=
  composite 43 (by decide +kernel)
theorem item11980863366538903 : PrimeCert.Good 11 11980863366538903 :=
  composite 224071 (by decide +kernel)
theorem item12075093019096423 : PrimeCert.Good 11 12075093019096423 :=
  composite 859 (by decide +kernel)
theorem item12217501628379979 : PrimeCert.Good 11 12217501628379979 :=
  composite 263 (by decide +kernel)
theorem item12264212391643951 : PrimeCert.Good 11 12264212391643951 :=
  composite 41 (by decide +kernel)
theorem item12305412471042979 : PrimeCert.Good 11 12305412471042979 :=
  composite 31643 (by decide +kernel)
theorem item12306300733191427 : PrimeCert.Good 11 12306300733191427 :=
  composite 2143 (by decide +kernel)
theorem item12434497905204187 : PrimeCert.Good 11 12434497905204187 :=
  composite 61 (by decide +kernel)
theorem item12442269294637351 : PrimeCert.Good 11 12442269294637351 :=
  composite 13 (by decide +kernel)
theorem item12491717144731351 : PrimeCert.Good 11 12491717144731351 :=
  composite 45481 (by decide +kernel)
theorem item12499931893581007 : PrimeCert.Good 11 12499931893581007 :=
  composite 37 (by decide +kernel)
theorem item12505798711454731 : PrimeCert.Good 11 12505798711454731 :=
  composite 47 (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr43609 : Nat.Prime 43609 := 
  lucas 14 [2, 2, 2, 3, 23, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr146767 : Nat.Prime 146767 := 
  lucas 3 [2, 3, 61, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12529611267679087 : PrimeCert.Good 11 12529611267679087 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 73, 1277, 43609, 146767] ⟨pr3, pr7, pr73, pr1277, pr43609, pr146767, trivial⟩ (by decide +kernel)⟩
theorem item12532422796992295 : PrimeCert.Good 11 12532422796992295 :=
  composite 5 (by decide +kernel)
theorem item12537187861193503 : PrimeCert.Good 11 12537187861193503 :=
  composite 22679 (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr9631 : Nat.Prime 9631 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr287939 : Nat.Prime 287939 := 
  lucas 2 [2, 7, 131, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr131, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2303513 : Nat.Prime 2303513 := 
  lucas 3 [2, 2, 2, 287939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr287939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12564528287560351 : PrimeCert.Good 11 12564528287560351 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 149, 181, 9631, 2303513] ⟨pr3, pr7, pr149, pr181, pr9631, pr2303513, trivial⟩ (by decide +kernel)⟩
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr35257 : Nat.Prime 35257 := 
  lucas 7 [2, 2, 2, 3, 13, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211543 : Nat.Prime 211543 := 
  lucas 5 [2, 3, 35257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr35257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr572303 : Nat.Prime 572303 := 
  lucas 5 [2, 61, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3433819 : Nat.Prime 3433819 := 
  lucas 2 [2, 3, 572303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr572303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13735277 : Nat.Prime 13735277 := 
  lucas 2 [2, 2, 3433819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3433819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12648084210595087 : PrimeCert.Good 11 12648084210595087 :=
  fun _ => ⟨2, by decide, by decide, success [3, 1451, 211543, 13735277] ⟨pr3, pr1451, pr211543, pr13735277, trivial⟩ (by decide +kernel)⟩
theorem item12665054170884679 : PrimeCert.Good 11 12665054170884679 :=
  composite 97 (by decide +kernel)
theorem item12729973875082279 : PrimeCert.Good 11 12729973875082279 :=
  composite 137 (by decide +kernel)
theorem pr7607 : Nat.Prime 7607 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr770123 : Nat.Prime 770123 := 
  lucas 2 [2, 419, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr419, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4441 : Nat.Prime 4441 := by norm_num
theorem pr2176091 : Nat.Prime 2176091 := 
  lucas 2 [2, 5, 7, 7, 4441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr4441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12748249745971279 : PrimeCert.Good 11 12748249745971279 :=
  fun _ => ⟨7, by decide, by decide, success [7607, 770123, 2176091] ⟨pr7607, pr770123, pr2176091, trivial⟩ (by decide +kernel)⟩
theorem item12816827336068351 : PrimeCert.Good 11 12816827336068351 :=
  composite 7333 (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr14369 : Nat.Prime 14369 := 
  lucas 3 [2, 2, 2, 2, 2, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr43891 : Nat.Prime 43891 := 
  lucas 3 [2, 3, 5, 7, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr267735101 : Nat.Prime 267735101 := 
  lucas 2 [2, 2, 5, 5, 61, 43891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr61, pr43891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4308735946221281 : Nat.Prime 4308735946221281 := 
  lucas 17 [2, 2, 2, 2, 2, 5, 7, 14369, 267735101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr14369, pr267735101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12926207838663907 : PrimeCert.Good 11 12926207838663907 :=
  fun _ => ⟨6, by decide, by decide, success [3, 4308735946221281] ⟨pr3, pr4308735946221281, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [9276726562706887, 9320122671282403, 9328979727217627, 9329021612549179, 9333266423806735, 9510163794641239, 9574507234880683, 9644560591195231, 9659549498323579, 9671571498028003, 9697647833930851, 9792323439916903, 9814150131770779, 9820179189305179, 9957573824560639, 9975878654705251, 9993388181811883, 10001068094367583, 10015339577730379, 10073906029020607, 10182742134085879, 10305656838118051, 10307272403698783, 10310488093997683, 10316276917301779, 10393486847963503, 10431587869038907, 10495923990787123, 10496825313124831, 10690896242854951, 10694148911320723, 10721005550255779, 10728439062204427, 10735052220424627, 10823798900789107, 11030097115260007, 11086850696681131, 11236835670318007, 11262769816177951, 11274613978163551, 11285221622554303, 11311051223426623, 11349322263143827, 11357239664068927, 11364852613871131, 11373815577071851, 11388434106293287, 11393118049815223, 11398341802228999, 11401040163964651, 11456763925516207, 11513727359546407, 11540214463129423, 11561564876481979, 11708873938433239, 11861613080405827, 11872869760096027, 11950995305004127, 11980863366538903, 12075093019096423, 12217501628379979, 12264212391643951, 12305412471042979, 12306300733191427, 12434497905204187, 12442269294637351, 12491717144731351, 12499931893581007, 12505798711454731, 12529611267679087, 12532422796992295, 12537187861193503, 12564528287560351, 12648084210595087, 12665054170884679, 12729973875082279, 12748249745971279, 12816827336068351, 12926207838663907]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item9276726562706887 (
  cons item9320122671282403 (
  cons item9328979727217627 (
  cons item9329021612549179 (
  cons item9333266423806735 (
  cons item9510163794641239 (
  cons item9574507234880683 (
  cons item9644560591195231 (
  cons item9659549498323579 (
  cons item9671571498028003 (
  cons item9697647833930851 (
  cons item9792323439916903 (
  cons item9814150131770779 (
  cons item9820179189305179 (
  cons item9957573824560639 (
  cons item9975878654705251 (
  cons item9993388181811883 (
  cons item10001068094367583 (
  cons item10015339577730379 (
  cons item10073906029020607 (
  cons item10182742134085879 (
  cons item10305656838118051 (
  cons item10307272403698783 (
  cons item10310488093997683 (
  cons item10316276917301779 (
  cons item10393486847963503 (
  cons item10431587869038907 (
  cons item10495923990787123 (
  cons item10496825313124831 (
  cons item10690896242854951 (
  cons item10694148911320723 (
  cons item10721005550255779 (
  cons item10728439062204427 (
  cons item10735052220424627 (
  cons item10823798900789107 (
  cons item11030097115260007 (
  cons item11086850696681131 (
  cons item11236835670318007 (
  cons item11262769816177951 (
  cons item11274613978163551 (
  cons item11285221622554303 (
  cons item11311051223426623 (
  cons item11349322263143827 (
  cons item11357239664068927 (
  cons item11364852613871131 (
  cons item11373815577071851 (
  cons item11388434106293287 (
  cons item11393118049815223 (
  cons item11398341802228999 (
  cons item11401040163964651 (
  cons item11456763925516207 (
  cons item11513727359546407 (
  cons item11540214463129423 (
  cons item11561564876481979 (
  cons item11708873938433239 (
  cons item11861613080405827 (
  cons item11872869760096027 (
  cons item11950995305004127 (
  cons item11980863366538903 (
  cons item12075093019096423 (
  cons item12217501628379979 (
  cons item12264212391643951 (
  cons item12305412471042979 (
  cons item12306300733191427 (
  cons item12434497905204187 (
  cons item12442269294637351 (
  cons item12491717144731351 (
  cons item12499931893581007 (
  cons item12505798711454731 (
  cons item12529611267679087 (
  cons item12532422796992295 (
  cons item12537187861193503 (
  cons item12564528287560351 (
  cons item12648084210595087 (
  cons item12665054170884679 (
  cons item12729973875082279 (
  cons item12748249745971279 (
  cons item12816827336068351 (
  cons item12926207838663907 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b3
