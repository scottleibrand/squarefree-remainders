import Basic
namespace Sieve.Rem14b9
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13779151 : Nat.Prime 13779151 := 
  lucas 6 [2, 3, 5, 5, 7, 11, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr11, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2973788810519 : Nat.Prime 2973788810519 := 
  lucas 7 [2, 29, 61, 61, 13779151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr61, pr61, pr13779151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19775695589951351 : Nat.Prime 19775695589951351 := 
  lucas 7 [2, 5, 5, 7, 19, 2973788810519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr19, pr2973788810519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39551391179902703 : Nat.Prime 39551391179902703 := 
  lucas 5 [2, 19775695589951351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19775695589951351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item118654173539709133 : Certify.Good 14 118654173539709133 :=
  ⟨10, by decide, by decide, by decide, success [3, 39551391179902703] ⟨pr3, pr39551391179902703, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr6043 : Nat.Prime 6043 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr58237 : Nat.Prime 58237 := 
  lucas 15 [2, 2, 3, 23, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22363009 : Nat.Prime 22363009 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 58237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr58237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1341780541 : Nat.Prime 1341780541 := 
  lucas 6 [2, 2, 3, 5, 22363009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr22363009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8050683247 : Nat.Prime 8050683247 := 
  lucas 3 [2, 3, 1341780541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1341780541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item119241833489833583 : Certify.Good 14 119241833489833583 :=
  ⟨9, by decide, by decide, by decide, success [3, 19, 43, 6043, 8050683247] ⟨pr3, pr19, pr43, pr6043, pr8050683247, trivial⟩ (by decide +kernel)⟩
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr30449 : Nat.Prime 30449 := 
  lucas 3 [2, 2, 2, 2, 11, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60899 : Nat.Prime 60899 := 
  lucas 2 [2, 30449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr30449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr76197720361361 : Nat.Prime 76197720361361 := 
  lucas 3 [2, 2, 2, 2, 5, 13, 79, 97, 157, 60899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr79, pr97, pr157, pr60899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item119401827806253199 : Certify.Good 14 119401827806253199 :=
  ⟨9, by decide, by decide, by decide, success [1567, 76197720361361] ⟨pr1567, pr76197720361361, trivial⟩ (by decide +kernel)⟩
theorem pr3541 : Nat.Prime 3541 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr68099 : Nat.Prime 68099 := 
  lucas 2 [2, 79, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr496039969 : Nat.Prime 496039969 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 809, 2129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr809, pr2129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item119614363331064799 : Certify.Good 14 119614363331064799 :=
  ⟨7, by decide, by decide, by decide, success [3541, 68099, 496039969] ⟨pr3541, pr68099, pr496039969, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr7001 : Nat.Prime 7001 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr2711 : Nat.Prime 2711 := by norm_num
theorem pr86753 : Nat.Prime 86753 := 
  lucas 3 [2, 2, 2, 2, 2, 2711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16218881436113 : Nat.Prime 16218881436113 := 
  lucas 3 [2, 2, 2, 2, 1669, 7001, 86753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1669, pr7001, pr86753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item120165692560161473 : Certify.Good 14 120165692560161473 :=
  ⟨8, by decide, by decide, by decide, success [31, 239, 16218881436113] ⟨pr31, pr239, pr16218881436113, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr2760701 : Nat.Prime 2760701 := 
  lucas 2 [2, 2, 5, 5, 19, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr19, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr7027 : Nat.Prime 7027 := by norm_num
theorem pr70271 : Nat.Prime 70271 := 
  lucas 11 [2, 5, 7027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439896461 : Nat.Prime 439896461 := 
  lucas 10 [2, 2, 5, 313, 70271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr313, pr70271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8797929221 : Nat.Prime 8797929221 := 
  lucas 2 [2, 2, 5, 439896461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr439896461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item121442259991720117 : Certify.Good 14 121442259991720117 :=
  ⟨9, by decide, by decide, by decide, success [5, 2760701, 8797929221] ⟨pr5, pr2760701, pr8797929221, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr61291 : Nat.Prime 61291 := 
  lucas 3 [2, 3, 3, 3, 5, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19031 : Nat.Prime 19031 := 
  lucas 11 [2, 5, 11, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3487199 : Nat.Prime 3487199 := 
  lucas 7 [2, 11, 13, 89, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr89, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122027103468065371 : Nat.Prime 122027103468065371 := 
  lucas 7 [2, 3, 5, 19031, 61291, 3487199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19031, pr61291, pr3487199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item122027103468065387 : Certify.Good 14 122027103468065387 :=
  ⟨4, by decide, by decide, by decide, success [122027103468065371] ⟨pr122027103468065371, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr702983 : Nat.Prime 702983 := 
  lucas 5 [2, 7, 149, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr149, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr13469 : Nat.Prime 13469 := 
  lucas 2 [2, 2, 7, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4365687974777053 : Nat.Prime 4365687974777053 := 
  lucas 5 [2, 2, 3, 7, 11, 499, 13469, 702983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr499, pr13469, pr702983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17462751899108213 : Nat.Prime 17462751899108213 := 
  lucas 2 [2, 2, 4365687974777053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4365687974777053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item122239263293758003 : Certify.Good 14 122239263293758003 :=
  ⟨9, by decide, by decide, by decide, success [7, 17462751899108213] ⟨pr7, pr17462751899108213, trivial⟩ (by decide +kernel)⟩
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr11831 : Nat.Prime 11831 := 
  lucas 7 [2, 5, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23663 : Nat.Prime 23663 := 
  lucas 5 [2, 11831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1883196193 : Nat.Prime 1883196193 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 829, 23663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr829, pr23663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr5838567316967551 : Nat.Prime 5838567316967551 := 
  lucas 6 [2, 3, 5, 5, 11, 1879, 1883196193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr1879, pr1883196193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item122609913656319083 : Certify.Good 14 122609913656319083 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 5838567316967551] ⟨pr3, pr7, pr5838567316967551, trivial⟩ (by decide +kernel)⟩
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr11813 : Nat.Prime 11813 := 
  lucas 2 [2, 2, 2953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236261 : Nat.Prime 236261 := 
  lucas 2 [2, 2, 5, 11813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62081 : Nat.Prime 62081 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 5, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2359079 : Nat.Prime 2359079 := 
  lucas 7 [2, 19, 62081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr62081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr17410003021 : Nat.Prime 17410003021 := 
  lucas 2 [2, 2, 3, 3, 5, 41, 2359079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr41, pr2359079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174100030211 : Nat.Prime 174100030211 := 
  lucas 2 [2, 5, 17410003021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17410003021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item123399141713043221 : Certify.Good 14 123399141713043221 :=
  ⟨3, by decide, by decide, by decide, success [3, 236261, 174100030211] ⟨pr3, pr236261, pr174100030211, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr254491 : Nat.Prime 254491 := 
  lucas 12 [2, 3, 5, 17, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47399457733 : Nat.Prime 47399457733 := 
  lucas 2 [2, 2, 3, 11, 17, 83, 254491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr17, pr83, pr254491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr12437 : Nat.Prime 12437 := 
  lucas 2 [2, 2, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3537042334951927 : Nat.Prime 3537042334951927 := 
  lucas 7 [2, 3, 12437, 47399457733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12437, pr47399457733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item123796481723317957 : Certify.Good 14 123796481723317957 :=
  ⟨9, by decide, by decide, by decide, success [5, 7, 3537042334951927] ⟨pr5, pr7, pr3537042334951927, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr66729209 : Nat.Prime 66729209 := 
  lucas 3 [2, 2, 2, 7, 13, 71, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr71, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr339649 : Nat.Prime 339649 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619519777 : Nat.Prime 619519777 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 19, 339649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr339649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item124020194037200203 : Certify.Good 14 124020194037200203 :=
  ⟨10, by decide, by decide, by decide, success [3, 66729209, 619519777] ⟨pr3, pr66729209, pr619519777, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr502087 : Nat.Prime 502087 := 
  lucas 3 [2, 3, 13, 41, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr41, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3073639042163 : Nat.Prime 3073639042163 := 
  lucas 5 [2, 13, 23, 29, 353, 502087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr23, pr29, pr353, pr502087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item124977237093389759 : Certify.Good 14 124977237093389759 :=
  ⟨4, by decide, by decide, by decide, success [73, 557, 3073639042163] ⟨pr73, pr557, pr3073639042163, trivial⟩ (by decide +kernel)⟩
theorem pr1128623 : Nat.Prime 1128623 := 
  lucas 5 [2, 11, 29, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr10267 : Nat.Prime 10267 := 
  lucas 2 [2, 3, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr63634867 : Nat.Prime 63634867 := 
  lucas 2 [2, 3, 1033, 10267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1033, pr10267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item125181866950259827 : Certify.Good 14 125181866950259827 :=
  ⟨6, by decide, by decide, by decide, success [3, 7, 83, 1128623, 63634867] ⟨pr3, pr7, pr83, pr1128623, pr63634867, trivial⟩ (by decide +kernel)⟩
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr880027 : Nat.Prime 880027 := 
  lucas 5 [2, 3, 7, 23, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1542523 : Nat.Prime 1542523 := 
  lucas 3 [2, 3, 317, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr317, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr286909279 : Nat.Prime 286909279 := 
  lucas 13 [2, 3, 31, 1542523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr1542523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item127001419771478107 : Certify.Good 14 127001419771478107 :=
  ⟨3, by decide, by decide, by decide, success [503, 880027, 286909279] ⟨pr503, pr880027, pr286909279, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr10163 : Nat.Prime 10163 := 
  lucas 2 [2, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20327 : Nat.Prime 20327 := 
  lucas 5 [2, 10163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21940760531 : Nat.Prime 21940760531 := 
  lucas 7 [2, 5, 13, 19, 19, 23, 20327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr19, pr19, pr23, pr20327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43881521063 : Nat.Prime 43881521063 := 
  lucas 5 [2, 21940760531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr21940760531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item127388362816538489 : Certify.Good 14 127388362816538489 :=
  ⟨11, by decide, by decide, by decide, success [3, 487, 1987, 43881521063] ⟨pr3, pr487, pr1987, pr43881521063, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr225457 : Nat.Prime 225457 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 11, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr19319 : Nat.Prime 19319 := 
  lucas 11 [2, 13, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8711207567 : Nat.Prime 8711207567 := 
  lucas 5 [2, 19319, 225457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19319, pr225457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item127729309231405471 : Certify.Good 14 127729309231405471 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 229, 3049, 8711207567] ⟨pr3, pr7, pr229, pr3049, pr8711207567, trivial⟩ (by decide +kernel)⟩
theorem pr4441 : Nat.Prime 4441 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr666167 : Nat.Prime 666167 := 
  lucas 5 [2, 397, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr397, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2627362649 : Nat.Prime 2627362649 := 
  lucas 3 [2, 2, 2, 17, 29, 666167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr29, pr666167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item127987581123048523 : Certify.Good 14 127987581123048523 :=
  ⟨1, by decide, by decide, by decide, success [7, 1567, 4441, 2627362649] ⟨pr7, pr1567, pr4441, pr2627362649, trivial⟩ (by decide +kernel)⟩
theorem pr6947 : Nat.Prime 6947 := by norm_num
theorem pr79847 : Nat.Prime 79847 := 
  lucas 5 [2, 13, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76653121 : Nat.Prime 76653121 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 5, 79847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr79847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr40111 : Nat.Prime 40111 := 
  lucas 3 [2, 3, 5, 7, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18447800018587 : Nat.Prime 18447800018587 := 
  lucas 2 [2, 3, 40111, 76653121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr40111, pr76653121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item128156866729123891 : Certify.Good 14 128156866729123891 :=
  ⟨1, by decide, by decide, by decide, success [6947, 18447800018587] ⟨pr6947, pr18447800018587, trivial⟩ (by decide +kernel)⟩
theorem pr126481 : Nat.Prime 126481 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5333 : Nat.Prime 5333 := by norm_num
theorem pr63997 : Nat.Prime 63997 := 
  lucas 2 [2, 2, 3, 5333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110074841 : Nat.Prime 110074841 := 
  lucas 11 [2, 2, 2, 5, 43, 63997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr43, pr63997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr339690959327 : Nat.Prime 339690959327 := 
  lucas 5 [2, 1543, 110074841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1543, pr110074841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item128893356679914877 : Certify.Good 14 128893356679914877 :=
  ⟨4, by decide, by decide, by decide, success [3, 126481, 339690959327] ⟨pr3, pr126481, pr339690959327, trivial⟩ (by decide +kernel)⟩
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr40361 : Nat.Prime 40361 := 
  lucas 3 [2, 2, 2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr4368151 : Nat.Prime 4368151 := 
  lucas 3 [2, 3, 3, 5, 5, 17, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr17, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item129327552387771599 : Certify.Good 14 129327552387771599 :=
  ⟨4, by decide, by decide, by decide, success [31, 23663, 40361, 4368151] ⟨pr31, pr23663, pr40361, pr4368151, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr4477741 : Nat.Prime 4477741 := 
  lucas 2 [2, 2, 3, 5, 37, 2017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37, pr2017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item129453717151738471 : Certify.Good 14 129453717151738471 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 311, 1867, 2371, 4477741] ⟨pr3, pr7, pr311, pr1867, pr2371, pr4477741, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [118654173539709133, 119241833489833583, 119401827806253199, 119614363331064799, 120165692560161473, 121442259991720117, 122027103468065387, 122239263293758003, 122609913656319083, 123399141713043221, 123796481723317957, 124020194037200203, 124977237093389759, 125181866950259827, 127001419771478107, 127388362816538489, 127729309231405471, 127987581123048523, 128156866729123891, 128893356679914877, 129327552387771599, 129453717151738471]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item118654173539709133 (
  cons item119241833489833583 (
  cons item119401827806253199 (
  cons item119614363331064799 (
  cons item120165692560161473 (
  cons item121442259991720117 (
  cons item122027103468065387 (
  cons item122239263293758003 (
  cons item122609913656319083 (
  cons item123399141713043221 (
  cons item123796481723317957 (
  cons item124020194037200203 (
  cons item124977237093389759 (
  cons item125181866950259827 (
  cons item127001419771478107 (
  cons item127388362816538489 (
  cons item127729309231405471 (
  cons item127987581123048523 (
  cons item128156866729123891 (
  cons item128893356679914877 (
  cons item129327552387771599 (
  cons item129453717151738471 (nil))))))))))))))))))))))
end Sieve.Rem14b9
