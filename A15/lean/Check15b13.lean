import Extra
namespace Sieve.Check15b13
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr2082979 : Nat.Prime 2082979 := 
  lucas 2 [2, 3, 3, 97, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37493623 : Nat.Prime 37493623 := 
  lucas 3 [2, 3, 3, 2082979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2082979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr2522720929933 : Nat.Prime 2522720929933 := 
  lucas 5 [2, 2, 3, 3, 3, 7, 89, 37493623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr89, pr37493623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item395368392301891607 : Extra.Classified 395368392301891607 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 439, 2522720929933] ⟨pr3, pr7, pr17, pr439, pr2522720929933, trivial⟩ (by decide +kernel)⟩
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr6389 : Nat.Prime 6389 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr127781 : Nat.Prime 127781 := 
  lucas 2 [2, 2, 5, 6389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr6389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr2412893071 : Nat.Prime 2412893071 := 
  lucas 3 [2, 3, 3, 3, 5, 7, 1063, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr7, pr1063, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item395576984235493649 : Extra.Classified 395576984235493649 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1283, 127781, 2412893071] ⟨pr1283, pr127781, pr2412893071, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr5303 : Nat.Prime 5303 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr125017681 : Nat.Prime 125017681 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 193, 2699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr193, pr2699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item396694651604319839 : Extra.Classified 396694651604319839 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [167, 3583, 5303, 125017681] ⟨pr167, pr3583, pr5303, pr125017681, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr352133 : Nat.Prime 352133 := 
  lucas 2 [2, 2, 11, 53, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr53, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3637 : Nat.Prime 3637 := by norm_num
theorem pr14549 : Nat.Prime 14549 := 
  lucas 2 [2, 2, 3637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr44383 : Nat.Prime 44383 := 
  lucas 3 [2, 3, 13, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397009376798770207 : Nat.Prime 397009376798770207 := 
  lucas 5 [2, 3, 3, 97, 14549, 44383, 352133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr14549, pr44383, pr352133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item397009376798770271 : Extra.Classified 397009376798770271 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [397009376798770207] ⟨pr397009376798770207, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr6551957 : Nat.Prime 6551957 := 
  lucas 2 [2, 2, 1193, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1193, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353805679 : Nat.Prime 353805679 := 
  lucas 3 [2, 3, 3, 3, 6551957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr6551957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1903220520542479 : Nat.Prime 1903220520542479 := 
  lucas 3 [2, 3, 3, 37, 41, 197, 353805679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr41, pr197, pr353805679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item397773088793386303 : Extra.Classified 397773088793386303 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [11, 19, 1903220520542479] ⟨pr11, pr19, pr1903220520542479, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr14149 : Nat.Prime 14149 := 
  lucas 6 [2, 2, 3, 3, 3, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11827 : Nat.Prime 11827 := 
  lucas 2 [2, 3, 3, 3, 3, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5711849651 : Nat.Prime 5711849651 := 
  lucas 2 [2, 5, 5, 13, 743, 11827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr743, pr11827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item398346799349443583 : Extra.Classified 398346799349443583 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 53, 14149, 5711849651] ⟨pr3, pr31, pr53, pr14149, pr5711849651, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr15373 : Nat.Prime 15373 := 
  lucas 2 [2, 2, 3, 3, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr23053 : Nat.Prime 23053 := 
  lucas 2 [2, 2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr25952975189 : Nat.Prime 25952975189 := 
  lucas 2 [2, 2, 7, 31, 1297, 23053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr31, pr1297, pr23053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item399374062668093881 : Extra.Classified 399374062668093881 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 11, 13, 15373, 25952975189] ⟨pr7, pr11, pr13, pr15373, pr25952975189, trivial⟩ (by decide +kernel)⟩
theorem pr3727 : Nat.Prime 3727 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13159 : Nat.Prime 13159 := 
  lucas 3 [2, 3, 3, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr45263 : Nat.Prime 45263 := 
  lucas 5 [2, 7, 53, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr53, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2733251519 : Nat.Prime 2733251519 := 
  lucas 11 [2, 109, 277, 45263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr277, pr45263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item402145425193405349 : Extra.Classified 402145425193405349 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 3727, 13159, 2733251519] ⟨pr3, pr3727, pr13159, pr2733251519, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr22571 : Nat.Prime 22571 := 
  lucas 6 [2, 5, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr135427 : Nat.Prime 135427 := 
  lucas 2 [2, 3, 22571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr22571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr253613 : Nat.Prime 253613 := 
  lucas 2 [2, 2, 19, 47, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr47, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr496231697906449 : Nat.Prime 496231697906449 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 43, 135427, 253613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr43, pr135427, pr253613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item403436370397947133 : Extra.Classified 403436370397947133 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 271, 496231697906449] ⟨pr3, pr271, pr496231697906449, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr3191 : Nat.Prime 3191 := by norm_num
theorem pr7951973 : Nat.Prime 7951973 := 
  lucas 2 [2, 2, 7, 89, 3191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr89, pr3191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr477118381 : Nat.Prime 477118381 := 
  lucas 6 [2, 2, 3, 5, 7951973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7951973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4771183811 : Nat.Prime 4771183811 := 
  lucas 2 [2, 5, 477118381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr477118381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr270621545759921 : Nat.Prime 270621545759921 := 
  lucas 3 [2, 2, 2, 2, 5, 709, 4771183811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr709, pr4771183811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item403496724728046307 : Extra.Classified 403496724728046307 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 71, 270621545759921] ⟨pr3, pr7, pr71, pr270621545759921, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr4200527 : Nat.Prime 4200527 := 
  lucas 5 [2, 11, 431, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr431, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85942782421 : Nat.Prime 85942782421 := 
  lucas 6 [2, 2, 3, 5, 11, 31, 4200527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr31, pr4200527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1012234091354539 : Nat.Prime 1012234091354539 := 
  lucas 2 [2, 3, 13, 151, 85942782421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr151, pr85942782421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item403881402450465157 : Extra.Classified 403881402450465157 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 19, 1012234091354539] ⟨pr3, pr7, pr19, pr1012234091354539, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr87556849 : Nat.Prime 87556849 := 
  lucas 11 [2, 2, 2, 2, 3, 53, 127, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr53, pr127, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr4628685491 : Nat.Prime 4628685491 := 
  lucas 6 [2, 5, 11, 13, 47, 61, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr13, pr47, pr61, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item405273116603977987 : Extra.Classified 405273116603977987 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [87556849, 4628685491] ⟨pr87556849, pr4628685491, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr38917 : Nat.Prime 38917 := 
  lucas 5 [2, 2, 3, 3, 23, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1048357 : Nat.Prime 1048357 := 
  lucas 2 [2, 2, 3, 3, 3, 17, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr17, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr928844303 : Nat.Prime 928844303 := 
  lucas 5 [2, 443, 1048357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr443, pr1048357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94742118907 : Nat.Prime 94742118907 := 
  lucas 2 [2, 3, 17, 928844303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr928844303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81115738913081819 : Nat.Prime 81115738913081819 := 
  lucas 2 [2, 11, 38917, 94742118907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr38917, pr94742118907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item405578694565413191 : Extra.Classified 405578694565413191 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 81115738913081819] ⟨pr5, pr81115738913081819, trivial⟩ (by decide +kernel)⟩
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr116159 : Nat.Prime 116159 := 
  lucas 7 [2, 7, 8297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr8297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53849 : Nat.Prime 53849 := 
  lucas 3 [2, 2, 2, 53, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr53, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107699 : Nat.Prime 107699 := 
  lucas 2 [2, 53849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1164496514491 : Nat.Prime 1164496514491 := 
  lucas 2 [2, 3, 3, 5, 17, 37, 191, 107699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr37, pr191, pr107699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item405800251880280223 : Extra.Classified 405800251880280223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 116159, 1164496514491] ⟨pr3, pr116159, pr1164496514491, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr110441 : Nat.Prime 110441 := 
  lucas 13 [2, 2, 2, 5, 11, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr662647 : Nat.Prime 662647 := 
  lucas 3 [2, 3, 110441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr110441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr505117 : Nat.Prime 505117 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204269314801 : Nat.Prime 204269314801 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 5, 337, 505117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr337, pr505117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406075345934814749 : Extra.Classified 406075345934814749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 662647, 204269314801] ⟨pr3, pr662647, pr204269314801, trivial⟩ (by decide +kernel)⟩
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr21871 : Nat.Prime 21871 := 
  lucas 6 [2, 3, 3, 3, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr232663 : Nat.Prime 232663 := 
  lucas 3 [2, 3, 17, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406170847066492237 : Extra.Classified 406170847066492237 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 13, 31, 5659, 21871, 232663] ⟨pr5, pr7, pr13, pr31, pr5659, pr21871, pr232663, trivial⟩ (by decide +kernel)⟩
theorem pr9871 : Nat.Prime 9871 := by norm_num
theorem pr98711 : Nat.Prime 98711 := 
  lucas 13 [2, 5, 9871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr9871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr8295743 : Nat.Prime 8295743 := 
  lucas 5 [2, 7, 13, 19, 2399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr19, pr2399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2505314387 : Nat.Prime 2505314387 := 
  lucas 2 [2, 151, 8295743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr8295743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406317331331824999 : Extra.Classified 406317331331824999 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 53, 98711, 2505314387] ⟨pr31, pr53, pr98711, pr2505314387, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr2351 : Nat.Prime 2351 := by norm_num
theorem pr14107 : Nat.Prime 14107 := 
  lucas 2 [2, 3, 2351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3611393 : Nat.Prime 3611393 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 14107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr14107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2267145851969 : Nat.Prime 2267145851969 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 17, 577, 3611393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr17, pr577, pr3611393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406574067071156681 : Extra.Classified 406574067071156681 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 11, 17, 137, 2267145851969] ⟨pr7, pr11, pr17, pr137, pr2267145851969, trivial⟩ (by decide +kernel)⟩
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr133013 : Nat.Prime 133013 := 
  lucas 2 [2, 2, 11, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13567327 : Nat.Prime 13567327 := 
  lucas 5 [2, 3, 17, 133013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr133013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr1276441 : Nat.Prime 1276441 := 
  lucas 19 [2, 2, 2, 3, 5, 11, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99562399 : Nat.Prime 99562399 := 
  lucas 12 [2, 3, 13, 1276441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1276441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406589482865395757 : Extra.Classified 406589482865395757 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 43, 13567327, 99562399] ⟨pr7, pr43, pr13567327, pr99562399, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr12517 : Nat.Prime 12517 := 
  lucas 6 [2, 2, 3, 7, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214561 : Nat.Prime 214561 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 3, 5, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83249669 : Nat.Prime 83249669 := 
  lucas 2 [2, 2, 97, 214561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr214561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr214659438015839 : Nat.Prime 214659438015839 := 
  lucas 11 [2, 103, 12517, 83249669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr12517, pr83249669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item406779635040014909 : Extra.Classified 406779635040014909 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 379, 214659438015839] ⟨pr5, pr379, pr214659438015839, trivial⟩ (by decide +kernel)⟩
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr61687 : Nat.Prime 61687 := 
  lucas 6 [2, 3, 3, 23, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr31070551 : Nat.Prime 31070551 := 
  lucas 15 [2, 3, 5, 5, 7, 127, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr127, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr869975429 : Nat.Prime 869975429 := 
  lucas 2 [2, 2, 7, 31070551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr31070551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item407916590768599907 : Extra.Classified 407916590768599907 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 691, 61687, 869975429] ⟨pr11, pr691, pr61687, pr869975429, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr801061 : Nat.Prime 801061 := 
  lucas 2 [2, 2, 3, 5, 13, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46602524737 : Nat.Prime 46602524737 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 101, 801061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr101, pr801061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr82486468784491 : Nat.Prime 82486468784491 := 
  lucas 2 [2, 3, 5, 59, 46602524737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr46602524737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item408555479889583987 : Extra.Classified 408555479889583987 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 13, 127, 82486468784491] ⟨pr3, pr13, pr127, pr82486468784491, trivial⟩ (by decide +kernel)⟩
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr18713 : Nat.Prime 18713 := 
  lucas 3 [2, 2, 2, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823373 : Nat.Prime 823373 := 
  lucas 2 [2, 2, 11, 18713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr18713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr99259 : Nat.Prime 99259 := 
  lucas 2 [2, 3, 71, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71236993193 : Nat.Prime 71236993193 := 
  lucas 3 [2, 2, 2, 283, 317, 99259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr283, pr317, pr99259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item410582317574100179 : Extra.Classified 410582317574100179 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 823373, 71236993193] ⟨pr7, pr823373, pr71236993193, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr3169 : Nat.Prime 3169 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr5051 : Nat.Prime 5051 := by norm_num
theorem pr9336148650893 : Nat.Prime 9336148650893 := 
  lucas 2 [2, 2, 7, 37, 563, 3169, 5051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr563, pr3169, pr5051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item411397390301600173 : Extra.Classified 411397390301600173 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 1259, 9336148650893] ⟨pr5, pr7, pr1259, pr9336148650893, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [395368392301891607, 395576984235493649, 396694651604319839, 397009376798770271, 397773088793386303, 398346799349443583, 399374062668093881, 402145425193405349, 403436370397947133, 403496724728046307, 403881402450465157, 405273116603977987, 405578694565413191, 405800251880280223, 406075345934814749, 406170847066492237, 406317331331824999, 406574067071156681, 406589482865395757, 406779635040014909, 407916590768599907, 408555479889583987, 410582317574100179, 411397390301600173]
theorem checked : Safe Extra.Classified entries :=
  cons item395368392301891607 (
  cons item395576984235493649 (
  cons item396694651604319839 (
  cons item397009376798770271 (
  cons item397773088793386303 (
  cons item398346799349443583 (
  cons item399374062668093881 (
  cons item402145425193405349 (
  cons item403436370397947133 (
  cons item403496724728046307 (
  cons item403881402450465157 (
  cons item405273116603977987 (
  cons item405578694565413191 (
  cons item405800251880280223 (
  cons item406075345934814749 (
  cons item406170847066492237 (
  cons item406317331331824999 (
  cons item406574067071156681 (
  cons item406589482865395757 (
  cons item406779635040014909 (
  cons item407916590768599907 (
  cons item408555479889583987 (
  cons item410582317574100179 (
  cons item411397390301600173 (nil))))))))))))))))))))))))
end Sieve.Check15b13
