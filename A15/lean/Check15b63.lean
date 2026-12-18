import Extra
namespace Sieve.Check15b63
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2273 : Nat.Prime 2273 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr15907 : Nat.Prime 15907 := 
  lucas 2 [2, 3, 11, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr152377 : Nat.Prime 152377 := 
  lucas 5 [2, 2, 2, 3, 7, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr10082267723255011 : Nat.Prime 10082267723255011 := 
  lucas 10 [2, 3, 5, 61, 2273, 15907, 152377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr61, pr2273, pr15907, pr152377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1139296252727818291 : Extra.Classified 1139296252727818291 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [113, 10082267723255011] ⟨pr113, pr10082267723255011, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr12511 : Nat.Prime 12511 := 
  lucas 3 [2, 3, 3, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr92269 : Nat.Prime 92269 := 
  lucas 10 [2, 2, 3, 3, 11, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1140791975092723871 : Extra.Classified 1140791975092723871 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [317, 733, 4253, 12511, 92269] ⟨pr317, pr733, pr4253, pr12511, pr92269, trivial⟩ (by decide +kernel)⟩
theorem pr8641 : Nat.Prime 8641 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr14321 : Nat.Prime 14321 := 
  lucas 3 [2, 2, 2, 2, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28643 : Nat.Prime 28643 := 
  lucas 2 [2, 14321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr17191 : Nat.Prime 17191 := 
  lucas 3 [2, 3, 3, 5, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1940208894156649 : Nat.Prime 1940208894156649 := 
  lucas 11 [2, 2, 2, 3, 19, 8641, 17191, 28643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr8641, pr17191, pr28643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54325849036386173 : Nat.Prime 54325849036386173 := 
  lucas 2 [2, 2, 7, 1940208894156649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1940208894156649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1140842829764110657 : Extra.Classified 1140842829764110657 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 54325849036386173] ⟨pr3, pr7, pr54325849036386173, trivial⟩ (by decide +kernel)⟩
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr8779 : Nat.Prime 8779 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr377557 : Nat.Prime 377557 := 
  lucas 2 [2, 2, 3, 73, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr73, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6596000076971 : Nat.Prime 6596000076971 := 
  lucas 2 [2, 5, 199, 8779, 377557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr199, pr8779, pr377557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr329800003848551 : Nat.Prime 329800003848551 := 
  lucas 11 [2, 5, 5, 6596000076971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr6596000076971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1141437813319839107 : Extra.Classified 1141437813319839107 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3461, 329800003848551] ⟨pr3461, pr329800003848551, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr36389 : Nat.Prime 36389 := 
  lucas 3 [2, 2, 11, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr38447 : Nat.Prime 38447 := 
  lucas 5 [2, 47, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47567628023 : Nat.Prime 47567628023 := 
  lucas 5 [2, 17, 36389, 38447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr36389, pr38447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1141710739690446391 : Extra.Classified 1141710739690446391 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [31, 587, 1319, 47567628023] ⟨pr31, pr587, pr1319, pr47567628023, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr425363 : Nat.Prime 425363 := 
  lucas 2 [2, 7, 23, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr31247 : Nat.Prime 31247 := 
  lucas 5 [2, 17, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212661082577 : Nat.Prime 212661082577 := 
  lucas 3 [2, 2, 2, 2, 31247, 425363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31247, pr425363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1142068485377960977 : Extra.Classified 1142068485377960977 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 19, 71, 1327, 212661082577] ⟨pr3, pr19, pr71, pr1327, pr212661082577, trivial⟩ (by decide +kernel)⟩
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr329471 : Nat.Prime 329471 := 
  lucas 7 [2, 5, 47, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr658943 : Nat.Prime 658943 := 
  lucas 5 [2, 329471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr329471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr6915151 : Nat.Prime 6915151 := 
  lucas 11 [2, 3, 3, 5, 5, 11, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr11, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17343198709 : Nat.Prime 17343198709 := 
  lucas 2 [2, 2, 3, 11, 19, 6915151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr19, pr6915151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1734319870901 : Nat.Prime 1734319870901 := 
  lucas 3 [2, 2, 5, 5, 17343198709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17343198709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1142817938691121739 : Extra.Classified 1142817938691121739 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [658943, 1734319870901] ⟨pr658943, pr1734319870901, trivial⟩ (by decide +kernel)⟩
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr15073 : Nat.Prime 15073 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr66347 : Nat.Prime 66347 := 
  lucas 2 [2, 7, 7, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr272473168264261 : Nat.Prime 272473168264261 := 
  lucas 7 [2, 2, 3, 5, 19, 239, 15073, 66347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr239, pr15073, pr66347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1143024940868591279 : Extra.Classified 1143024940868591279 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 839, 272473168264261] ⟨pr5, pr839, pr272473168264261, trivial⟩ (by decide +kernel)⟩
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr7001 : Nat.Prime 7001 := by norm_num
theorem pr126019 : Nat.Prime 126019 := 
  lucas 3 [2, 3, 3, 7001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3528533 : Nat.Prime 3528533 := 
  lucas 3 [2, 2, 7, 126019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr126019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr126493 : Nat.Prime 126493 := 
  lucas 5 [2, 2, 3, 83, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr83, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541643027 : Nat.Prime 541643027 := 
  lucas 2 [2, 2141, 126493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2141, pr126493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1144811971698645721 : Extra.Classified 1144811971698645721 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [599, 3528533, 541643027] ⟨pr599, pr3528533, pr541643027, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr36791 : Nat.Prime 36791 := 
  lucas 17 [2, 5, 13, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73583 : Nat.Prime 73583 := 
  lucas 5 [2, 36791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr36791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9712957 : Nat.Prime 9712957 := 
  lucas 2 [2, 2, 3, 11, 73583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr73583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr23576012401 : Nat.Prime 23576012401 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 5, 139, 281, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr139, pr281, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1144963973411898817 : Extra.Classified 1144963973411898817 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 9712957, 23576012401] ⟨pr5, pr9712957, pr23576012401, trivial⟩ (by decide +kernel)⟩
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr603919 : Nat.Prime 603919 := 
  lucas 3 [2, 3, 3, 7, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr142673 : Nat.Prime 142673 := 
  lucas 3 [2, 2, 2, 2, 37, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr94949 : Nat.Prime 94949 := 
  lucas 2 [2, 2, 7, 3391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr3391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1329287 : Nat.Prime 1329287 := 
  lucas 5 [2, 7, 94949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr94949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1896533641511 : Nat.Prime 1896533641511 := 
  lucas 11 [2, 5, 142673, 1329287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr142673, pr1329287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1145352700247681641 : Extra.Classified 1145352700247681641 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [603919, 1896533641511] ⟨pr603919, pr1896533641511, trivial⟩ (by decide +kernel)⟩
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr1295201 : Nat.Prime 1295201 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr170966533 : Nat.Prime 170966533 := 
  lucas 7 [2, 2, 3, 11, 1295201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1295201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7703 : Nat.Prime 7703 := by norm_num
theorem pr2633910407399 : Nat.Prime 2633910407399 := 
  lucas 13 [2, 7703, 170966533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7703, pr170966533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr948207746663641 : Nat.Prime 948207746663641 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 2633910407399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr2633910407399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1146383165716342481 : Extra.Classified 1146383165716342481 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 13, 31, 948207746663641] ⟨pr3, pr13, pr31, pr948207746663641, trivial⟩ (by decide +kernel)⟩
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr10861 : Nat.Prime 10861 := 
  lucas 2 [2, 2, 3, 5, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2454587 : Nat.Prime 2454587 := 
  lucas 2 [2, 113, 10861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr10861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr19196726007773 : Nat.Prime 19196726007773 := 
  lucas 2 [2, 2, 293, 6673, 2454587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr293, pr6673, pr2454587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1148290559606957573 : Extra.Classified 1148290559606957573 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 127, 157, 19196726007773] ⟨pr3, pr127, pr157, pr19196726007773, trivial⟩ (by decide +kernel)⟩
theorem pr7963 : Nat.Prime 7963 := by norm_num
theorem pr1035191 : Nat.Prime 1035191 := 
  lucas 11 [2, 5, 13, 7963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr7963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20703821 : Nat.Prime 20703821 := 
  lucas 2 [2, 2, 5, 1035191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1035191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr14087 : Nat.Prime 14087 := 
  lucas 5 [2, 7043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84523 : Nat.Prime 84523 := 
  lucas 2 [2, 3, 14087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr507139 : Nat.Prime 507139 := 
  lucas 3 [2, 3, 84523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr84523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6085669 : Nat.Prime 6085669 := 
  lucas 6 [2, 2, 3, 507139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr507139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1789186687 : Nat.Prime 1789186687 := 
  lucas 3 [2, 3, 7, 7, 6085669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr6085669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1148333028000162349 : Extra.Classified 1148333028000162349 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 20703821, 1789186687] ⟨pr31, pr20703821, pr1789186687, trivial⟩ (by decide +kernel)⟩
theorem pr45319 : Nat.Prime 45319 := 
  lucas 3 [2, 3, 7, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10604647 : Nat.Prime 10604647 := 
  lucas 3 [2, 3, 3, 13, 45319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr45319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6173 : Nat.Prime 6173 := by norm_num
theorem pr1296331 : Nat.Prime 1296331 := 
  lucas 2 [2, 3, 5, 7, 6173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr6173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr382802655776271823 : Nat.Prime 382802655776271823 := 
  lucas 19 [2, 3, 3, 7, 13, 17, 1296331, 10604647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr17, pr1296331, pr10604647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1148407967328815533 : Extra.Classified 1148407967328815533 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 382802655776271823] ⟨pr3, pr382802655776271823, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr44971 : Nat.Prime 44971 := 
  lucas 3 [2, 3, 5, 1499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr77619947 : Nat.Prime 77619947 := 
  lucas 2 [2, 863, 44971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr863, pr44971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1148449248071115257 : Extra.Classified 1148449248071115257 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 457, 811, 1901, 77619947] ⟨pr3, pr7, pr457, pr811, pr1901, pr77619947, trivial⟩ (by decide +kernel)⟩
theorem pr8179 : Nat.Prime 8179 := by norm_num
theorem pr198831491 : Nat.Prime 198831491 := 
  lucas 2 [2, 5, 11, 13, 17, 8179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr13, pr17, pr8179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38557 : Nat.Prime 38557 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5781236581 : Nat.Prime 5781236581 := 
  lucas 10 [2, 2, 3, 3, 5, 7, 7, 17, 38557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr7, pr17, pr38557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1149491889223972303 : Extra.Classified 1149491889223972303 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [198831491, 5781236581] ⟨pr198831491, pr5781236581, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr1327759 : Nat.Prime 1327759 := 
  lucas 3 [2, 3, 19, 19, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr19, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2609 : Nat.Prime 2609 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr34141 : Nat.Prime 34141 := 
  lucas 2 [2, 2, 3, 5, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2128835362132279 : Nat.Prime 2128835362132279 := 
  lucas 6 [2, 3, 3, 2609, 34141, 1327759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2609, pr34141, pr1327759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229914219110286133 : Nat.Prime 229914219110286133 := 
  lucas 2 [2, 2, 3, 3, 3, 2128835362132279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr2128835362132279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1149571095551431177 : Extra.Classified 1149571095551431177 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 229914219110286133] ⟨pr5, pr229914219110286133, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr67349 : Nat.Prime 67349 := 
  lucas 2 [2, 2, 113, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr113, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3232753 : Nat.Prime 3232753 := 
  lucas 5 [2, 2, 2, 2, 3, 67349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr67349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr31271 : Nat.Prime 31271 := 
  lucas 7 [2, 5, 53, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr375253 : Nat.Prime 375253 := 
  lucas 5 [2, 2, 3, 31271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13509109 : Nat.Prime 13509109 := 
  lucas 7 [2, 2, 3, 3, 375253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr375253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16940422687 : Nat.Prime 16940422687 := 
  lucas 3 [2, 3, 11, 19, 13509109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr13509109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1150048247516013539 : Extra.Classified 1150048247516013539 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 3232753, 16940422687] ⟨pr3, pr7, pr3232753, pr16940422687, trivial⟩ (by decide +kernel)⟩
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr5273 : Nat.Prime 5273 := by norm_num
theorem pr8861 : Nat.Prime 8861 := by norm_num
theorem pr13859818545069127 : Nat.Prime 13859818545069127 := 
  lucas 7 [2, 3, 3, 3, 7, 227, 3457, 5273, 8861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr227, pr3457, pr5273, pr8861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1150364939240745733 : Extra.Classified 1150364939240745733 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [83, 13859818545069127] ⟨pr83, pr13859818545069127, trivial⟩ (by decide +kernel)⟩
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr3710209 : Nat.Prime 3710209 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 4831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr4831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr86423 : Nat.Prime 86423 := 
  lucas 5 [2, 7, 6173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22559467940186893 : Nat.Prime 22559467940186893 := 
  lucas 2 [2, 2, 3, 11, 13, 41, 86423, 3710209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr41, pr86423, pr3710209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1150532864949533591 : Extra.Classified 1150532864949533591 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 22559467940186893] ⟨pr3, pr17, pr22559467940186893, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr53017841 : Nat.Prime 53017841 := 
  lucas 3 [2, 2, 2, 2, 5, 587, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr587, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr14869 : Nat.Prime 14869 := 
  lucas 2 [2, 2, 3, 3, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7234809331 : Nat.Prime 7234809331 := 
  lucas 10 [2, 3, 5, 7, 7, 331, 14869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr331, pr14869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1150721912328824137 : Extra.Classified 1150721912328824137 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 53017841, 7234809331] ⟨pr3, pr53017841, pr7234809331, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr14413031881 : Nat.Prime 14413031881 := 
  lucas 7 [2, 2, 2, 3, 5, 13, 23, 127, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr13, pr23, pr127, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160590001218103 : Nat.Prime 160590001218103 := 
  lucas 6 [2, 3, 3, 619, 14413031881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr619, pr14413031881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr164444161247337473 : Nat.Prime 164444161247337473 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 160590001218103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr160590001218103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1151109128731370503 : Extra.Classified 1151109128731370503 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 164444161247337473] ⟨pr7, pr164444161247337473, trivial⟩ (by decide +kernel)⟩
theorem pr8867 : Nat.Prime 8867 := by norm_num
theorem pr26177 : Nat.Prime 26177 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr174495883 : Nat.Prime 174495883 := 
  lucas 2 [2, 3, 11, 101, 26177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr101, pr26177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1152551792703483589 : Extra.Classified 1152551792703483589 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [23, 139, 233, 8867, 174495883] ⟨pr23, pr139, pr233, pr8867, pr174495883, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1139296252727818291, 1140791975092723871, 1140842829764110657, 1141437813319839107, 1141710739690446391, 1142068485377960977, 1142817938691121739, 1143024940868591279, 1144811971698645721, 1144963973411898817, 1145352700247681641, 1146383165716342481, 1148290559606957573, 1148333028000162349, 1148407967328815533, 1148449248071115257, 1149491889223972303, 1149571095551431177, 1150048247516013539, 1150364939240745733, 1150532864949533591, 1150721912328824137, 1151109128731370503, 1152551792703483589]
theorem checked : Safe Extra.Classified entries :=
  cons item1139296252727818291 (
  cons item1140791975092723871 (
  cons item1140842829764110657 (
  cons item1141437813319839107 (
  cons item1141710739690446391 (
  cons item1142068485377960977 (
  cons item1142817938691121739 (
  cons item1143024940868591279 (
  cons item1144811971698645721 (
  cons item1144963973411898817 (
  cons item1145352700247681641 (
  cons item1146383165716342481 (
  cons item1148290559606957573 (
  cons item1148333028000162349 (
  cons item1148407967328815533 (
  cons item1148449248071115257 (
  cons item1149491889223972303 (
  cons item1149571095551431177 (
  cons item1150048247516013539 (
  cons item1150364939240745733 (
  cons item1150532864949533591 (
  cons item1150721912328824137 (
  cons item1151109128731370503 (
  cons item1152551792703483589 (nil))))))))))))))))))))))))
end Sieve.Check15b63
