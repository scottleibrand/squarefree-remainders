import Extra
namespace Sieve.Check15b102
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr67763 : Nat.Prime 67763 := 
  lucas 2 [2, 17, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406579 : Nat.Prime 406579 := 
  lucas 10 [2, 3, 67763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8339748449 : Nat.Prime 8339748449 := 
  lucas 3 [2, 2, 2, 2, 2, 641, 406579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr641, pr406579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr25349 : Nat.Prime 25349 := 
  lucas 2 [2, 2, 6337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1267451 : Nat.Prime 1267451 := 
  lucas 2 [2, 5, 5, 25349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr25349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr570792015617408947 : Nat.Prime 570792015617408947 := 
  lucas 2 [2, 3, 3, 3, 1267451, 8339748449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1267451, pr8339748449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1712376046852230937 : Extra.Classified 1712376046852230937 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 570792015617408947] ⟨pr3, pr570792015617408947, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr4159 : Nat.Prime 4159 := by norm_num
theorem pr5521 : Nat.Prime 5521 := by norm_num
theorem pr496891 : Nat.Prime 496891 := 
  lucas 3 [2, 3, 3, 5, 5521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr129277 : Nat.Prime 129277 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1798624178597 : Nat.Prime 1798624178597 := 
  lucas 3 [2, 2, 7, 129277, 496891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr129277, pr496891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1713029452561747399 : Extra.Classified 1713029452561747399 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [229, 4159, 1798624178597] ⟨pr229, pr4159, pr1798624178597, trivial⟩ (by decide +kernel)⟩
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr6089 : Nat.Prime 6089 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr7681 : Nat.Prime 7681 := by norm_num
theorem pr92173 : Nat.Prime 92173 := 
  lucas 2 [2, 2, 3, 7681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr758215099 : Nat.Prime 758215099 := 
  lucas 2 [2, 3, 3, 457, 92173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr457, pr92173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr258539217317417 : Nat.Prime 258539217317417 := 
  lucas 3 [2, 2, 2, 7, 6089, 758215099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr6089, pr758215099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1713856471597157309 : Extra.Classified 1713856471597157309 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 947, 258539217317417] ⟨pr7, pr947, pr258539217317417, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr153501613 : Nat.Prime 153501613 := 
  lucas 13 [2, 2, 3, 11, 197, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr197, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1713984842559120101 : Nat.Prime 1713984842559120101 := 
  lucas 2 [2, 2, 5, 5, 17, 29, 293, 773, 153501613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17, pr29, pr293, pr773, pr153501613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1713984842559120133 : Extra.Classified 1713984842559120133 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1713984842559120101] ⟨pr1713984842559120101, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr5303 : Nat.Prime 5303 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr10039 : Nat.Prime 10039 := 
  lucas 3 [2, 3, 7, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1146734893 : Nat.Prime 1146734893 := 
  lucas 2 [2, 2, 3, 3, 19, 167, 10039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr167, pr10039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1714083480094255183 : Extra.Classified 1714083480094255183 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 67, 601, 5303, 1146734893] ⟨pr7, pr67, pr601, pr5303, pr1146734893, trivial⟩ (by decide +kernel)⟩
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr13591 : Nat.Prime 13591 := 
  lucas 3 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr27283 : Nat.Prime 27283 := 
  lucas 5 [2, 3, 4547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr125392669 : Nat.Prime 125392669 := 
  lucas 2 [2, 2, 3, 383, 27283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr383, pr27283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr501570677 : Nat.Prime 501570677 := 
  lucas 2 [2, 2, 125392669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr125392669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12037696249 : Nat.Prime 12037696249 := 
  lucas 7 [2, 2, 2, 3, 501570677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr501570677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1714409771137546673 : Extra.Classified 1714409771137546673 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 499, 13591, 12037696249] ⟨pr3, pr7, pr499, pr13591, pr12037696249, trivial⟩ (by decide +kernel)⟩
theorem pr4073 : Nat.Prime 4073 := by norm_num
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr54667 : Nat.Prime 54667 := 
  lucas 2 [2, 3, 3, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr56635013 : Nat.Prime 56635013 := 
  lucas 2 [2, 2, 7, 37, 54667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr54667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr4839008780747 : Nat.Prime 4839008780747 := 
  lucas 2 [2, 7, 17, 359, 56635013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr359, pr56635013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1714707600466480229 : Extra.Classified 1714707600466480229 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 29, 4073, 4839008780747] ⟨pr3, pr29, pr4073, pr4839008780747, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr9427973 : Nat.Prime 9427973 := 
  lucas 3 [2, 2, 67, 127, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr127, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9431 : Nat.Prime 9431 := by norm_num
theorem pr1034439592265143 : Nat.Prime 1034439592265143 := 
  lucas 6 [2, 3, 7, 277, 9431, 9427973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr277, pr9431, pr9427973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1716135283567876333 : Extra.Classified 1716135283567876333 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 79, 1034439592265143] ⟨pr3, pr7, pr79, pr1034439592265143, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr8039 : Nat.Prime 8039 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr14543 : Nat.Prime 14543 := 
  lucas 5 [2, 11, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr20201 : Nat.Prime 20201 := 
  lucas 6 [2, 2, 2, 5, 5, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1717366800830139407 : Extra.Classified 1717366800830139407 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 31, 1117, 8039, 14543, 20201] ⟨pr3, pr7, pr31, pr1117, pr8039, pr14543, pr20201, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr66161 : Nat.Prime 66161 := 
  lucas 3 [2, 2, 2, 2, 5, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8087 : Nat.Prime 8087 := by norm_num
theorem pr161741 : Nat.Prime 161741 := 
  lucas 2 [2, 2, 5, 8087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr8087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1940893 : Nat.Prime 1940893 := 
  lucas 2 [2, 2, 3, 161741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr161741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr13379131 : Nat.Prime 13379131 := 
  lucas 2 [2, 3, 3, 5, 61, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr61, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1718033233797219271 : Extra.Classified 1718033233797219271 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [66161, 1940893, 13379131] ⟨pr66161, pr1940893, pr13379131, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr847969 : Nat.Prime 847969 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 11, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3391877 : Nat.Prime 3391877 := 
  lucas 2 [2, 2, 847969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr847969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5801 : Nat.Prime 5801 := by norm_num
theorem pr7433 : Nat.Prime 7433 := by norm_num
theorem pr14867 : Nat.Prime 14867 := 
  lucas 2 [2, 7433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1718304961458541567 : Nat.Prime 1718304961458541567 := 
  lucas 3 [2, 3, 11, 89, 5801, 14867, 3391877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr89, pr5801, pr14867, pr3391877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1718304961458542591 : Extra.Classified 1718304961458542591 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1718304961458541567] ⟨pr1718304961458541567, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr4993 : Nat.Prime 4993 := by norm_num
theorem pr19973 : Nat.Prime 19973 := 
  lucas 2 [2, 2, 4993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2676383 : Nat.Prime 2676383 := 
  lucas 5 [2, 67, 19973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr19973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr98411 : Nat.Prime 98411 := 
  lucas 2 [2, 5, 13, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr121832819 : Nat.Prime 121832819 := 
  lucas 2 [2, 619, 98411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr619, pr98411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1718721746469692491 : Extra.Classified 1718721746469692491 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 251, 2676383, 121832819] ⟨pr3, pr7, pr251, pr2676383, pr121832819, trivial⟩ (by decide +kernel)⟩
theorem pr9187 : Nat.Prime 9187 := by norm_num
theorem pr46945571 : Nat.Prime 46945571 := 
  lucas 2 [2, 5, 7, 73, 9187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr73, pr9187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr146751854947 : Nat.Prime 146751854947 := 
  lucas 11 [2, 3, 521, 46945571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr521, pr46945571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr573236225719773521 : Nat.Prime 573236225719773521 := 
  lucas 3 [2, 2, 2, 2, 5, 157, 311, 146751854947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr157, pr311, pr146751854947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1719708677159321587 : Extra.Classified 1719708677159321587 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 573236225719773521] ⟨pr3, pr573236225719773521, trivial⟩ (by decide +kernel)⟩
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr7841 : Nat.Prime 7841 := by norm_num
theorem pr15683 : Nat.Prime 15683 := 
  lucas 2 [2, 7841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr48623 : Nat.Prime 48623 := 
  lucas 5 [2, 7, 23, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr489341873 : Nat.Prime 489341873 := 
  lucas 3 [2, 2, 2, 2, 17, 37, 48623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr37, pr48623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1720289655237708083 : Extra.Classified 1720289655237708083 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 31, 1033, 15683, 489341873] ⟨pr7, pr31, pr1033, pr15683, pr489341873, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr9682147 : Nat.Prime 9682147 := 
  lucas 3 [2, 3, 3, 3, 17, 53, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr53, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr10271 : Nat.Prime 10271 := 
  lucas 7 [2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61627 : Nat.Prime 61627 := 
  lucas 3 [2, 3, 10271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9719944455923011 : Nat.Prime 9719944455923011 := 
  lucas 7 [2, 3, 3, 5, 181, 61627, 9682147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr181, pr61627, pr9682147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1720430168698373203 : Extra.Classified 1720430168698373203 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 59, 9719944455923011] ⟨pr3, pr59, pr9719944455923011, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr26821 : Nat.Prime 26821 := 
  lucas 2 [2, 2, 3, 3, 5, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr268211 : Nat.Prime 268211 := 
  lucas 6 [2, 5, 26821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr26821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr536423 : Nat.Prime 536423 := 
  lucas 5 [2, 268211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr268211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr28619 : Nat.Prime 28619 := 
  lucas 2 [2, 41, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201999 : Nat.Prime 1201999 := 
  lucas 7 [2, 3, 7, 28619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr28619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19343397287311 : Nat.Prime 19343397287311 := 
  lucas 3 [2, 3, 5, 536423, 1201999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr536423, pr1201999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr573531729568771151 : Nat.Prime 573531729568771151 := 
  lucas 19 [2, 5, 5, 593, 19343397287311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr593, pr19343397287311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1720595188706314477 : Extra.Classified 1720595188706314477 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 573531729568771151] ⟨pr3, pr573531729568771151, trivial⟩ (by decide +kernel)⟩
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr102409 : Nat.Prime 102409 := 
  lucas 7 [2, 2, 2, 3, 17, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr950768284594951 : Nat.Prime 950768284594951 := 
  lucas 15 [2, 3, 3, 5, 5, 59, 89, 3929, 102409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr59, pr89, pr3929, pr102409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1721841363401464453 : Extra.Classified 1721841363401464453 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [1811, 950768284594951] ⟨pr1811, pr950768284594951, trivial⟩ (by decide +kernel)⟩
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr3761897 : Nat.Prime 3761897 := 
  lucas 3 [2, 2, 2, 17, 139, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr139, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5642845501 : Nat.Prime 5642845501 := 
  lucas 6 [2, 2, 3, 5, 5, 5, 3761897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr3761897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10695652505033437 : Nat.Prime 10695652505033437 := 
  lucas 5 [2, 2, 3, 3, 37, 1423, 5642845501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37, pr1423, pr5642845501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1722000053310383389 : Extra.Classified 1722000053310383389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 23, 10695652505033437] ⟨pr7, pr23, pr10695652505033437, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr30427 : Nat.Prime 30427 := 
  lucas 5 [2, 3, 11, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr206348893882561 : Nat.Prime 206348893882561 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 11, 11, 13, 499, 30427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr11, pr11, pr13, pr499, pr30427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1722394217237736683 : Extra.Classified 1722394217237736683 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 491, 206348893882561] ⟨pr17, pr491, pr206348893882561, trivial⟩ (by decide +kernel)⟩
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr317831 : Nat.Prime 317831 := 
  lucas 26 [2, 5, 37, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55938257 : Nat.Prime 55938257 := 
  lucas 5 [2, 2, 2, 2, 11, 317831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr317831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1723706905510280083 : Extra.Classified 1723706905510280083 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1019, 2707, 11171, 55938257] ⟨pr1019, pr2707, pr11171, pr55938257, trivial⟩ (by decide +kernel)⟩
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr442973 : Nat.Prime 442973 := 
  lucas 2 [2, 2, 59, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr885947 : Nat.Prime 885947 := 
  lucas 2 [2, 442973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr442973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2457616979 : Nat.Prime 2457616979 := 
  lucas 2 [2, 19, 73, 885947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr73, pr885947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr464592828944119 : Nat.Prime 464592828944119 := 
  lucas 13 [2, 3, 7, 7, 643, 2457616979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr643, pr2457616979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1724103988211625673 : Extra.Classified 1724103988211625673 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 1237, 464592828944119] ⟨pr3, pr1237, pr464592828944119, trivial⟩ (by decide +kernel)⟩
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr561373 : Nat.Prime 561373 := 
  lucas 2 [2, 2, 3, 7, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr2063607149 : Nat.Prime 2063607149 := 
  lucas 2 [2, 2, 919, 561373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr919, pr561373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3070647437713 : Nat.Prime 3070647437713 := 
  lucas 5 [2, 2, 2, 2, 3, 31, 2063607149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr2063607149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67554243629687 : Nat.Prime 67554243629687 := 
  lucas 5 [2, 11, 3070647437713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr3070647437713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr945759410815619 : Nat.Prime 945759410815619 := 
  lucas 2 [2, 7, 67554243629687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr67554243629687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1724119405916877533 : Extra.Classified 1724119405916877533 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1823, 945759410815619] ⟨pr1823, pr945759410815619, trivial⟩ (by decide +kernel)⟩
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr39094981 : Nat.Prime 39094981 := 
  lucas 18 [2, 2, 3, 5, 349, 1867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr349, pr1867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr187417 : Nat.Prime 187417 := 
  lucas 5 [2, 2, 2, 3, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8821343357 : Nat.Prime 8821343357 := 
  lucas 2 [2, 2, 7, 41, 41, 187417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr41, pr41, pr187417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1724351254681960181 : Extra.Classified 1724351254681960181 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 39094981, 8821343357] ⟨pr5, pr39094981, pr8821343357, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr262981 : Nat.Prime 262981 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4357 : Nat.Prime 4357 := by norm_num
theorem pr1908367 : Nat.Prime 1908367 := 
  lucas 3 [2, 3, 73, 4357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr4357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7633469 : Nat.Prime 7633469 := 
  lucas 2 [2, 2, 1908367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1908367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1724359658707296209 : Extra.Classified 1724359658707296209 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 277, 443, 262981, 7633469] ⟨pr7, pr277, pr443, pr262981, pr7633469, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1712376046852230937, 1713029452561747399, 1713856471597157309, 1713984842559120133, 1714083480094255183, 1714409771137546673, 1714707600466480229, 1716135283567876333, 1717366800830139407, 1718033233797219271, 1718304961458542591, 1718721746469692491, 1719708677159321587, 1720289655237708083, 1720430168698373203, 1720595188706314477, 1721841363401464453, 1722000053310383389, 1722394217237736683, 1723706905510280083, 1724103988211625673, 1724119405916877533, 1724351254681960181, 1724359658707296209]
theorem checked : Safe Extra.Classified entries :=
  cons item1712376046852230937 (
  cons item1713029452561747399 (
  cons item1713856471597157309 (
  cons item1713984842559120133 (
  cons item1714083480094255183 (
  cons item1714409771137546673 (
  cons item1714707600466480229 (
  cons item1716135283567876333 (
  cons item1717366800830139407 (
  cons item1718033233797219271 (
  cons item1718304961458542591 (
  cons item1718721746469692491 (
  cons item1719708677159321587 (
  cons item1720289655237708083 (
  cons item1720430168698373203 (
  cons item1720595188706314477 (
  cons item1721841363401464453 (
  cons item1722000053310383389 (
  cons item1722394217237736683 (
  cons item1723706905510280083 (
  cons item1724103988211625673 (
  cons item1724119405916877533 (
  cons item1724351254681960181 (
  cons item1724359658707296209 (nil))))))))))))))))))))))))
end Sieve.Check15b102
