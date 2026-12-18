import Extra
namespace Sieve.Check15b74
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr11213 : Nat.Prime 11213 := 
  lucas 2 [2, 2, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4229 : Nat.Prime 4229 := by norm_num
theorem pr474197771 : Nat.Prime 474197771 := 
  lucas 2 [2, 5, 4229, 11213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4229, pr11213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr95596373842517 : Nat.Prime 95596373842517 := 
  lucas 2 [2, 2, 101, 499, 474197771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr101, pr499, pr474197771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1309765918016325449 : Extra.Classified 1309765918016325449 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 4567, 95596373842517] ⟨pr3, pr4567, pr95596373842517, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr89849 : Nat.Prime 89849 := 
  lucas 3 [2, 2, 2, 11, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2293 : Nat.Prime 2293 := by norm_num
theorem pr481531 : Nat.Prime 481531 := 
  lucas 2 [2, 3, 5, 7, 2293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr2293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr615396619 : Nat.Prime 615396619 := 
  lucas 3 [2, 3, 3, 71, 481531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr71, pr481531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1310162204592482077 : Extra.Classified 1310162204592482077 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 7, 677, 89849, 615396619] ⟨pr5, pr7, pr677, pr89849, pr615396619, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr24749 : Nat.Prime 24749 := 
  lucas 2 [2, 2, 23, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1088957 : Nat.Prime 1088957 := 
  lucas 2 [2, 2, 11, 24749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr24749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr7525783 : Nat.Prime 7525783 := 
  lucas 3 [2, 3, 3, 11, 191, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr191, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90309397 : Nat.Prime 90309397 := 
  lucas 2 [2, 2, 3, 7525783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7525783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38833040711 : Nat.Prime 38833040711 := 
  lucas 11 [2, 5, 43, 90309397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr90309397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1310912856919381241 : Extra.Classified 1310912856919381241 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [31, 1088957, 38833040711] ⟨pr31, pr1088957, pr38833040711, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr31883 : Nat.Prime 31883 := 
  lucas 2 [2, 19, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191299 : Nat.Prime 191299 := 
  lucas 3 [2, 3, 31883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr3472591 : Nat.Prime 3472591 := 
  lucas 11 [2, 3, 5, 11, 17, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr17, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111602935199113 : Nat.Prime 111602935199113 := 
  lucas 10 [2, 2, 2, 3, 7, 191299, 3472591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr191299, pr3472591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr262266897717915551 : Nat.Prime 262266897717915551 := 
  lucas 13 [2, 5, 5, 47, 111602935199113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr47, pr111602935199113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1311334488589577771 : Extra.Classified 1311334488589577771 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 262266897717915551] ⟨pr5, pr262266897717915551, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr53507 : Nat.Prime 53507 := 
  lucas 2 [2, 31, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1284169 : Nat.Prime 1284169 := 
  lucas 7 [2, 2, 2, 3, 53507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr1707707 : Nat.Prime 1707707 := 
  lucas 5 [2, 7, 11, 13, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr13, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1312564754251415891 : Extra.Classified 1312564754251415891 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [23, 53, 491, 1284169, 1707707] ⟨pr23, pr53, pr491, pr1284169, pr1707707, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr60383 : Nat.Prime 60383 := 
  lucas 5 [2, 7, 19, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1313066185708873549 : Extra.Classified 1313066185708873549 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 59, 1459, 2371, 7103, 60383] ⟨pr3, pr5, pr59, pr1459, pr2371, pr7103, pr60383, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr157721 : Nat.Prime 157721 := 
  lucas 6 [2, 2, 2, 5, 3943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr3943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr946327 : Nat.Prime 946327 := 
  lucas 3 [2, 3, 157721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr760846909 : Nat.Prime 760846909 := 
  lucas 6 [2, 2, 3, 67, 946327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr67, pr946327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr14939 : Nat.Prime 14939 := 
  lucas 2 [2, 7, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1728621569 : Nat.Prime 1728621569 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 113, 14939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr113, pr14939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1315216377604380253 : Extra.Classified 1315216377604380253 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [760846909, 1728621569] ⟨pr760846909, pr1728621569, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr796493 : Nat.Prime 796493 := 
  lucas 2 [2, 2, 173, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr173, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr38839122130339 : Nat.Prime 38839122130339 := 
  lucas 3 [2, 3, 3, 83, 127, 257, 796493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr83, pr127, pr257, pr796493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1316995792317665167 : Extra.Classified 1316995792317665167 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 89, 127, 38839122130339] ⟨pr3, pr89, pr127, pr38839122130339, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr41777 : Nat.Prime 41777 := 
  lucas 3 [2, 2, 2, 2, 7, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22032270707 : Nat.Prime 22032270707 := 
  lucas 2 [2, 457, 577, 41777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr457, pr577, pr41777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9059 : Nat.Prime 9059 := by norm_num
theorem pr18119 : Nat.Prime 18119 := 
  lucas 17 [2, 9059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3992027129401331 : Nat.Prime 3992027129401331 := 
  lucas 2 [2, 5, 18119, 22032270707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr18119, pr22032270707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119760813882039931 : Nat.Prime 119760813882039931 := 
  lucas 3 [2, 3, 5, 3992027129401331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr3992027129401331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1317368952702439249 : Extra.Classified 1317368952702439249 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 119760813882039931] ⟨pr11, pr119760813882039931, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr27701 : Nat.Prime 27701 := 
  lucas 2 [2, 2, 5, 5, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr236178727 : Nat.Prime 236178727 := 
  lucas 3 [2, 3, 7, 7, 29, 27701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr29, pr27701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70177 : Nat.Prime 70177 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr265690123 : Nat.Prime 265690123 := 
  lucas 2 [2, 3, 631, 70177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr631, pr70177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1317757455558885937 : Extra.Classified 1317757455558885937 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 236178727, 265690123] ⟨pr3, pr7, pr236178727, pr265690123, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr84121 : Nat.Prime 84121 := 
  lucas 13 [2, 2, 2, 3, 5, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr504727 : Nat.Prime 504727 := 
  lucas 13 [2, 3, 84121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr84121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331335105329 : Nat.Prime 331335105329 := 
  lucas 3 [2, 2, 2, 2, 89, 461, 504727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr89, pr461, pr504727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1318378739417932637 : Extra.Classified 1318378739417932637 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 223, 2549, 331335105329] ⟨pr7, pr223, pr2549, pr331335105329, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr3571 : Nat.Prime 3571 := by norm_num
theorem pr19647643 : Nat.Prime 19647643 := 
  lucas 3 [2, 3, 7, 131, 3571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr131, pr3571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr137983 : Nat.Prime 137983 := 
  lucas 5 [2, 3, 13, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827899 : Nat.Prime 827899 := 
  lucas 3 [2, 3, 137983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr137983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1177272379 : Nat.Prime 1177272379 := 
  lucas 17 [2, 3, 3, 79, 827899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr79, pr827899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1318445762732104241 : Extra.Classified 1318445762732104241 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 19, 19647643, 1177272379] ⟨pr3, pr19, pr19647643, pr1177272379, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr371141 : Nat.Prime 371141 := 
  lucas 10 [2, 2, 5, 7, 11, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr4327 : Nat.Prime 4327 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr152570021 : Nat.Prime 152570021 := 
  lucas 3 [2, 2, 5, 41, 43, 4327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr43, pr4327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3554881489301 : Nat.Prime 3554881489301 := 
  lucas 2 [2, 2, 5, 5, 233, 152570021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr233, pr152570021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1319362270820662457 : Extra.Classified 1319362270820662457 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [371141, 3554881489301] ⟨pr371141, pr3554881489301, trivial⟩ (by decide +kernel)⟩
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr5044187 : Nat.Prime 5044187 := 
  lucas 2 [2, 7, 127, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr127, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6576622178430019 : Nat.Prime 6576622178430019 := 
  lucas 2 [2, 3, 11, 13, 13, 41, 2851, 5044187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr13, pr41, pr2851, pr5044187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1321901057864434331 : Extra.Classified 1321901057864434331 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 67, 6576622178430019] ⟨pr3, pr67, pr6576622178430019, trivial⟩ (by decide +kernel)⟩
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr7741 : Nat.Prime 7741 := by norm_num
theorem pr9521 : Nat.Prime 9521 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr27947 : Nat.Prime 27947 := 
  lucas 2 [2, 89, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1323524221805233739 : Extra.Classified 1323524221805233739 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 11, 1669, 7741, 9521, 27947] ⟨pr5, pr7, pr11, pr1669, pr7741, pr9521, pr27947, trivial⟩ (by decide +kernel)⟩
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr131746427 : Nat.Prime 131746427 := 
  lucas 2 [2, 7, 2719, 3461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2719, pr3461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr228711797273 : Nat.Prime 228711797273 := 
  lucas 3 [2, 2, 2, 7, 31, 131746427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr31, pr131746427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1323694913727001187 : Extra.Classified 1323694913727001187 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [2371, 2441, 228711797273] ⟨pr2371, pr2441, pr228711797273, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr3393781 : Nat.Prime 3393781 := 
  lucas 7 [2, 2, 3, 5, 13, 19, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr19, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr7867 : Nat.Prime 7867 := by norm_num
theorem pr628918702491613 : Nat.Prime 628918702491613 := 
  lucas 2 [2, 2, 3, 13, 151, 7867, 3393781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr151, pr7867, pr3393781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1323873868744845877 : Extra.Classified 1323873868744845877 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 421, 628918702491613] ⟨pr5, pr421, pr628918702491613, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr150881 : Nat.Prime 150881 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr14759861 : Nat.Prime 14759861 := 
  lucas 3 [2, 2, 5, 569, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr569, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22269825875411 : Nat.Prime 22269825875411 := 
  lucas 2 [2, 5, 150881, 14759861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr150881, pr14759861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1324186116377813599 : Extra.Classified 1324186116377813599 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [97, 613, 22269825875411] ⟨pr97, pr613, pr22269825875411, trivial⟩ (by decide +kernel)⟩
theorem pr128657 : Nat.Prime 128657 := 
  lucas 6 [2, 2, 2, 2, 11, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr41113 : Nat.Prime 41113 := 
  lucas 5 [2, 2, 2, 3, 3, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr108702773 : Nat.Prime 108702773 := 
  lucas 2 [2, 2, 661, 41113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr661, pr41113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37844418433819867 : Nat.Prime 37844418433819867 := 
  lucas 2 [2, 3, 11, 41, 128657, 108702773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr41, pr128657, pr108702773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1324554645183695473 : Extra.Classified 1324554645183695473 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 37844418433819867] ⟨pr5, pr7, pr37844418433819867, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr8311 : Nat.Prime 8311 := by norm_num
theorem pr126460177 : Nat.Prime 126460177 := 
  lucas 10 [2, 2, 2, 2, 3, 317, 8311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr317, pr8311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr26387 : Nat.Prime 26387 := 
  lucas 2 [2, 79, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr205396409 : Nat.Prime 205396409 := 
  lucas 12 [2, 2, 2, 7, 139, 26387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr139, pr26387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1324697778102528139 : Extra.Classified 1324697778102528139 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 126460177, 205396409] ⟨pr3, pr17, pr126460177, pr205396409, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr41269 : Nat.Prime 41269 := 
  lucas 2 [2, 2, 3, 19, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8039 : Nat.Prime 8039 := by norm_num
theorem pr313922951 : Nat.Prime 313922951 := 
  lucas 11 [2, 5, 5, 11, 71, 8039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr11, pr71, pr8039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1883537707 : Nat.Prime 1883537707 := 
  lucas 2 [2, 3, 313922951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr313922951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1324937127006469237 : Extra.Classified 1324937127006469237 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 487, 41269, 1883537707] ⟨pr5, pr7, pr487, pr41269, pr1883537707, trivial⟩ (by decide +kernel)⟩
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr217409 : Nat.Prime 217409 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 43, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr43, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1325172083790189287 : Extra.Classified 1325172083790189287 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 101, 863, 1499, 4241, 217409] ⟨pr11, pr101, pr863, pr1499, pr4241, pr217409, trivial⟩ (by decide +kernel)⟩
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr17597 : Nat.Prime 17597 := 
  lucas 2 [2, 2, 53, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61723 : Nat.Prime 61723 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr464403853 : Nat.Prime 464403853 := 
  lucas 2 [2, 2, 3, 3, 11, 19, 61723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr19, pr61723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1325198275851842057 : Extra.Classified 1325198275851842057 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 5231, 17597, 464403853] ⟨pr31, pr5231, pr17597, pr464403853, trivial⟩ (by decide +kernel)⟩
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr10589 : Nat.Prime 10589 := 
  lucas 2 [2, 2, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84713 : Nat.Prime 84713 := 
  lucas 3 [2, 2, 2, 10589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93523153 : Nat.Prime 93523153 := 
  lucas 5 [2, 2, 2, 2, 3, 23, 84713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr84713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr4604063 : Nat.Prime 4604063 := 
  lucas 5 [2, 1129, 2039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1129, pr2039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1325345211204826843 : Nat.Prime 1325345211204826843 := 
  lucas 2 [2, 3, 3, 3, 3, 19, 4604063, 93523153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr19, pr4604063, pr93523153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1325345211204830939 : Extra.Classified 1325345211204830939 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1325345211204826843] ⟨pr1325345211204826843, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1309765918016325449, 1310162204592482077, 1310912856919381241, 1311334488589577771, 1312564754251415891, 1313066185708873549, 1315216377604380253, 1316995792317665167, 1317368952702439249, 1317757455558885937, 1318378739417932637, 1318445762732104241, 1319362270820662457, 1321901057864434331, 1323524221805233739, 1323694913727001187, 1323873868744845877, 1324186116377813599, 1324554645183695473, 1324697778102528139, 1324937127006469237, 1325172083790189287, 1325198275851842057, 1325345211204830939]
theorem checked : Safe Extra.Classified entries :=
  cons item1309765918016325449 (
  cons item1310162204592482077 (
  cons item1310912856919381241 (
  cons item1311334488589577771 (
  cons item1312564754251415891 (
  cons item1313066185708873549 (
  cons item1315216377604380253 (
  cons item1316995792317665167 (
  cons item1317368952702439249 (
  cons item1317757455558885937 (
  cons item1318378739417932637 (
  cons item1318445762732104241 (
  cons item1319362270820662457 (
  cons item1321901057864434331 (
  cons item1323524221805233739 (
  cons item1323694913727001187 (
  cons item1323873868744845877 (
  cons item1324186116377813599 (
  cons item1324554645183695473 (
  cons item1324697778102528139 (
  cons item1324937127006469237 (
  cons item1325172083790189287 (
  cons item1325198275851842057 (
  cons item1325345211204830939 (nil))))))))))))))))))))))))
end Sieve.Check15b74
