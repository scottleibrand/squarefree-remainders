import Extra
namespace Sieve.Check15b57
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr21529 : Nat.Prime 21529 := 
  lucas 11 [2, 2, 2, 3, 3, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86117 : Nat.Prime 86117 := 
  lucas 2 [2, 2, 21529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr12328343 : Nat.Prime 12328343 := 
  lucas 10 [2, 13, 163, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr163, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39721921147 : Nat.Prime 39721921147 := 
  lucas 2 [2, 3, 3, 179, 12328343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr179, pr12328343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1057006399175607539 : Extra.Classified 1057006399175607539 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 103, 86117, 39721921147] ⟨pr3, pr103, pr86117, pr39721921147, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr515377 : Nat.Prime 515377 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1793989 : Nat.Prime 1793989 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 7, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr7, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1057514103678681877 : Extra.Classified 1057514103678681877 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 41, 547, 515377, 1793989] ⟨pr3, pr17, pr41, pr547, pr515377, pr1793989, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr198391 : Nat.Prime 198391 := 
  lucas 13 [2, 3, 5, 17, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr51949 : Nat.Prime 51949 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11117087 : Nat.Prime 11117087 := 
  lucas 5 [2, 107, 51949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr51949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19966288253 : Nat.Prime 19966288253 := 
  lucas 2 [2, 2, 449, 11117087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr449, pr11117087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1057622215377850537 : Extra.Classified 1057622215377850537 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 89, 198391, 19966288253] ⟨pr3, pr89, pr198391, pr19966288253, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr80309 : Nat.Prime 80309 := 
  lucas 2 [2, 2, 17, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160619 : Nat.Prime 160619 := 
  lucas 2 [2, 80309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr80309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr294923 : Nat.Prime 294923 := 
  lucas 5 [2, 167, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45759649267543 : Nat.Prime 45759649267543 := 
  lucas 6 [2, 3, 7, 23, 160619, 294923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr160619, pr294923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1057642773520722383 : Extra.Classified 1057642773520722383 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [29, 797, 45759649267543] ⟨pr29, pr797, pr45759649267543, trivial⟩ (by decide +kernel)⟩
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr50321 : Nat.Prime 50321 := 
  lucas 6 [2, 2, 2, 2, 5, 17, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr17, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1111543 : Nat.Prime 1111543 := 
  lucas 3 [2, 3, 61, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr18264874577 : Nat.Prime 18264874577 := 
  lucas 3 [2, 2, 2, 2, 13, 79, 1111543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr79, pr1111543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1057891873381188799 : Extra.Classified 1057891873381188799 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1151, 50321, 18264874577] ⟨pr1151, pr50321, pr18264874577, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2341 : Nat.Prime 2341 := by norm_num
theorem pr8753 : Nat.Prime 8753 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr223063 : Nat.Prime 223063 := 
  lucas 3 [2, 3, 7, 47, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr47, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3702293971136191 : Nat.Prime 3702293971136191 := 
  lucas 6 [2, 3, 3, 3, 3, 5, 2341, 8753, 223063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr2341, pr8753, pr223063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81450467364996203 : Nat.Prime 81450467364996203 := 
  lucas 2 [2, 11, 3702293971136191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr3702293971136191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1058856075744950641 : Extra.Classified 1058856075744950641 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [13, 81450467364996203] ⟨pr13, pr81450467364996203, trivial⟩ (by decide +kernel)⟩
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr166013 : Nat.Prime 166013 := 
  lucas 2 [2, 2, 7, 7, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr99131 : Nat.Prime 99131 := 
  lucas 6 [2, 5, 23, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173082727 : Nat.Prime 173082727 := 
  lucas 5 [2, 3, 3, 97, 99131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr99131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57467965514903 : Nat.Prime 57467965514903 := 
  lucas 5 [2, 166013, 173082727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr166013, pr173082727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1061145983232687991 : Extra.Classified 1061145983232687991 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 1231, 57467965514903] ⟨pr3, pr5, pr1231, pr57467965514903, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr93229 : Nat.Prime 93229 := 
  lucas 6 [2, 2, 3, 17, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372917 : Nat.Prime 372917 := 
  lucas 2 [2, 2, 93229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr93229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr472151 : Nat.Prime 472151 := 
  lucas 7 [2, 5, 5, 7, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5381 : Nat.Prime 5381 := by norm_num
theorem pr107621 : Nat.Prime 107621 := 
  lucas 2 [2, 2, 5, 5381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr860969 : Nat.Prime 860969 := 
  lucas 3 [2, 2, 2, 107621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr107621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1061154573562429789 : Extra.Classified 1061154573562429789 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 372917, 472151, 860969] ⟨pr7, pr372917, pr472151, pr860969, trivial⟩ (by decide +kernel)⟩
theorem pr4079 : Nat.Prime 4079 := by norm_num
theorem pr57107 : Nat.Prime 57107 := 
  lucas 2 [2, 7, 4079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr18858658963 : Nat.Prime 18858658963 := 
  lucas 2 [2, 3, 11, 13, 13, 19, 23, 53, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr13, pr19, pr23, pr53, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641194404743 : Nat.Prime 641194404743 := 
  lucas 5 [2, 17, 18858658963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr18858658963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1061883977278098577 : Extra.Classified 1061883977278098577 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [29, 57107, 641194404743] ⟨pr29, pr57107, pr641194404743, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr11597 : Nat.Prime 11597 := 
  lucas 3 [2, 2, 13, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr358769 : Nat.Prime 358769 := 
  lucas 6 [2, 2, 2, 2, 17, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr717539 : Nat.Prime 717539 := 
  lucas 2 [2, 358769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr358769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr18236129 : Nat.Prime 18236129 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 43, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr43, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1062238074033228241 : Extra.Classified 1062238074033228241 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11597, 717539, 18236129] ⟨pr7, pr11597, pr717539, pr18236129, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr213079 : Nat.Prime 213079 := 
  lucas 11 [2, 3, 17, 2089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr2089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr7903007507 : Nat.Prime 7903007507 := 
  lucas 2 [2, 23, 31, 1297, 4273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr31, pr1297, pr4273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1062581874984539491 : Extra.Classified 1062581874984539491 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [631, 213079, 7903007507] ⟨pr631, pr213079, pr7903007507, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr846983 : Nat.Prime 846983 := 
  lucas 5 [2, 19, 31, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11857763 : Nat.Prime 11857763 := 
  lucas 2 [2, 7, 846983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr846983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr16233799288573 : Nat.Prime 16233799288573 := 
  lucas 6 [2, 2, 3, 3, 17, 2237, 11857763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr2237, pr11857763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34285784097466177 : Nat.Prime 34285784097466177 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 3, 11, 16233799288573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr16233799288573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1062859307021455583 : Extra.Classified 1062859307021455583 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [31, 34285784097466177] ⟨pr31, pr34285784097466177, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr478421 : Nat.Prime 478421 := 
  lucas 2 [2, 2, 5, 19, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr956843 : Nat.Prime 956843 := 
  lucas 2 [2, 478421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr478421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1913687 : Nat.Prime 1913687 := 
  lucas 5 [2, 956843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr956843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr13997 : Nat.Prime 13997 := 
  lucas 2 [2, 2, 3499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111977 : Nat.Prime 111977 := 
  lucas 3 [2, 2, 2, 13997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1752216097 : Nat.Prime 1752216097 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 163, 111977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr163, pr111977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1062962233628229659 : Extra.Classified 1062962233628229659 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [317, 1913687, 1752216097] ⟨pr317, pr1913687, pr1752216097, trivial⟩ (by decide +kernel)⟩
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr23593 : Nat.Prime 23593 := 
  lucas 5 [2, 2, 2, 3, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr849349 : Nat.Prime 849349 := 
  lucas 2 [2, 2, 3, 3, 23593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28099 : Nat.Prime 28099 := 
  lucas 2 [2, 3, 3, 7, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1123961 : Nat.Prime 1123961 := 
  lucas 3 [2, 2, 2, 5, 28099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr28099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1063580978770975039 : Extra.Classified 1063580978770975039 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [859, 1297, 849349, 1123961] ⟨pr859, pr1297, pr849349, pr1123961, trivial⟩ (by decide +kernel)⟩
theorem pr10141 : Nat.Prime 10141 := 
  lucas 2 [2, 2, 3, 5, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr405641 : Nat.Prime 405641 := 
  lucas 3 [2, 2, 2, 5, 10141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr10141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38941537 : Nat.Prime 38941537 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 405641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr405641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr105071 : Nat.Prime 105071 := 
  lucas 7 [2, 5, 7, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr621179753 : Nat.Prime 621179753 := 
  lucas 3 [2, 2, 2, 739, 105071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr739, pr105071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27331909133 : Nat.Prime 27331909133 := 
  lucas 2 [2, 2, 11, 621179753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr621179753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1064346550783357423 : Extra.Classified 1064346550783357423 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [38941537, 27331909133] ⟨pr38941537, pr27331909133, trivial⟩ (by decide +kernel)⟩
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr11213 : Nat.Prime 11213 := 
  lucas 2 [2, 2, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr182921 : Nat.Prime 182921 := 
  lucas 11 [2, 2, 2, 5, 17, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr59965760005829 : Nat.Prime 59965760005829 := 
  lucas 2 [2, 2, 7309, 11213, 182921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7309, pr11213, pr182921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1064632103143488067 : Nat.Prime 1064632103143488067 := 
  lucas 5 [2, 3, 11, 269, 59965760005829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr269, pr59965760005829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1064632103143488083 : Extra.Classified 1064632103143488083 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1064632103143488067] ⟨pr1064632103143488067, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr20611 : Nat.Prime 20611 := 
  lucas 2 [2, 3, 3, 5, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2609 : Nat.Prime 2609 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr345017 : Nat.Prime 345017 := 
  lucas 3 [2, 2, 2, 7, 61, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr61, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177440684601628213 : Nat.Prime 177440684601628213 := 
  lucas 2 [2, 2, 3, 797, 2609, 20611, 345017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr797, pr2609, pr20611, pr345017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1064644107609769279 : Nat.Prime 1064644107609769279 := 
  lucas 3 [2, 3, 177440684601628213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr177440684601628213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1064644107609769283 : Extra.Classified 1064644107609769283 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1064644107609769279] ⟨pr1064644107609769279, trivial⟩ (by decide +kernel)⟩
theorem pr81131 : Nat.Prime 81131 := 
  lucas 2 [2, 5, 7, 19, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162263 : Nat.Prime 162263 := 
  lucas 5 [2, 81131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr81131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7321 : Nat.Prime 7321 := by norm_num
theorem pr87853 : Nat.Prime 87853 := 
  lucas 2 [2, 2, 3, 7321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84865999 : Nat.Prime 84865999 := 
  lucas 6 [2, 3, 7, 23, 87853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr87853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211655801507 : Nat.Prime 211655801507 := 
  lucas 2 [2, 29, 43, 84865999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr43, pr84865999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1064661064917840587 : Extra.Classified 1064661064917840587 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [31, 162263, 211655801507] ⟨pr31, pr162263, pr211655801507, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr28859 : Nat.Prime 28859 := 
  lucas 2 [2, 47, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr865771 : Nat.Prime 865771 := 
  lucas 10 [2, 3, 5, 28859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr28859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6491 : Nat.Prime 6491 := by norm_num
theorem pr12983 : Nat.Prime 12983 := 
  lucas 5 [2, 6491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr1448850869 : Nat.Prime 1448850869 := 
  lucas 2 [2, 2, 23, 1213, 12983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1213, pr12983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1064962732783544183 : Extra.Classified 1064962732783544183 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 283, 865771, 1448850869] ⟨pr3, pr283, pr865771, pr1448850869, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr75167 : Nat.Prime 75167 := 
  lucas 5 [2, 7, 7, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15913 : Nat.Prime 15913 := 
  lucas 5 [2, 2, 2, 3, 3, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr668347 : Nat.Prime 668347 := 
  lucas 2 [2, 3, 7, 15913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr15913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr75797 : Nat.Prime 75797 := 
  lucas 2 [2, 2, 7, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4244633 : Nat.Prime 4244633 := 
  lucas 3 [2, 2, 2, 7, 75797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr75797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1066201700625053617 : Extra.Classified 1066201700625053617 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 75167, 668347, 4244633] ⟨pr5, pr75167, pr668347, pr4244633, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr17791 : Nat.Prime 17791 := 
  lucas 3 [2, 3, 5, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52612033 : Nat.Prime 52612033 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 11, 29, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr29, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr23885862983 : Nat.Prime 23885862983 := 
  lucas 5 [2, 227, 52612033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr52612033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143315177899 : Nat.Prime 143315177899 := 
  lucas 2 [2, 3, 23885862983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23885862983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1068332818270465183 : Extra.Classified 1068332818270465183 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [419, 17791, 143315177899] ⟨pr419, pr17791, pr143315177899, trivial⟩ (by decide +kernel)⟩
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr2243 : Nat.Prime 2243 := by norm_num
theorem pr40723909 : Nat.Prime 40723909 := 
  lucas 6 [2, 2, 3, 17, 89, 2243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr89, pr2243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr39013504823 : Nat.Prime 39013504823 := 
  lucas 5 [2, 479, 40723909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr479, pr40723909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1069066668601647083 : Extra.Classified 1069066668601647083 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 29, 89, 3539, 39013504823] ⟨pr3, pr29, pr89, pr3539, pr39013504823, trivial⟩ (by decide +kernel)⟩
theorem pr3889 : Nat.Prime 3889 := by norm_num
theorem pr38891 : Nat.Prime 38891 := 
  lucas 2 [2, 5, 3889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr1195721 : Nat.Prime 1195721 := 
  lucas 3 [2, 2, 2, 5, 167, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr167, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr188923919 : Nat.Prime 188923919 := 
  lucas 7 [2, 79, 1195721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr1195721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr377847839 : Nat.Prime 377847839 := 
  lucas 13 [2, 188923919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr188923919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1069757896556154103 : Nat.Prime 1069757896556154103 := 
  lucas 5 [2, 3, 11, 1103, 38891, 377847839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1103, pr38891, pr377847839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1069757896556154359 : Extra.Classified 1069757896556154359 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1069757896556154103] ⟨pr1069757896556154103, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr41351 : Nat.Prime 41351 := 
  lucas 7 [2, 5, 5, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95701 : Nat.Prime 95701 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1069890272480903323 : Extra.Classified 1069890272480903323 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 67, 89, 127, 41351, 95701] ⟨pr3, pr7, pr17, pr67, pr89, pr127, pr41351, pr95701, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1057006399175607539, 1057514103678681877, 1057622215377850537, 1057642773520722383, 1057891873381188799, 1058856075744950641, 1061145983232687991, 1061154573562429789, 1061883977278098577, 1062238074033228241, 1062581874984539491, 1062859307021455583, 1062962233628229659, 1063580978770975039, 1064346550783357423, 1064632103143488083, 1064644107609769283, 1064661064917840587, 1064962732783544183, 1066201700625053617, 1068332818270465183, 1069066668601647083, 1069757896556154359, 1069890272480903323]
theorem checked : Safe Extra.Classified entries :=
  cons item1057006399175607539 (
  cons item1057514103678681877 (
  cons item1057622215377850537 (
  cons item1057642773520722383 (
  cons item1057891873381188799 (
  cons item1058856075744950641 (
  cons item1061145983232687991 (
  cons item1061154573562429789 (
  cons item1061883977278098577 (
  cons item1062238074033228241 (
  cons item1062581874984539491 (
  cons item1062859307021455583 (
  cons item1062962233628229659 (
  cons item1063580978770975039 (
  cons item1064346550783357423 (
  cons item1064632103143488083 (
  cons item1064644107609769283 (
  cons item1064661064917840587 (
  cons item1064962732783544183 (
  cons item1066201700625053617 (
  cons item1068332818270465183 (
  cons item1069066668601647083 (
  cons item1069757896556154359 (
  cons item1069890272480903323 (nil))))))))))))))))))))))))
end Sieve.Check15b57
