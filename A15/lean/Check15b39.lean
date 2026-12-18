import Extra
namespace Sieve.Check15b39
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr2791 : Nat.Prime 2791 := by norm_num
theorem pr3912983 : Nat.Prime 3912983 := 
  lucas 5 [2, 701, 2791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr701, pr2791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571295519 : Nat.Prime 571295519 := 
  lucas 7 [2, 73, 3912983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr3912983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97120238231 : Nat.Prime 97120238231 := 
  lucas 7 [2, 5, 17, 571295519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr571295519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802845906140134973 : Extra.Classified 802845906140134973 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 113, 4877, 97120238231] ⟨pr3, pr5, pr113, pr4877, pr97120238231, trivial⟩ (by decide +kernel)⟩
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr277363 : Nat.Prime 277363 := 
  lucas 3 [2, 3, 3, 19, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62892614977 : Nat.Prime 62892614977 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 1181, 277363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr1181, pr277363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr70921 : Nat.Prime 70921 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709211 : Nat.Prime 709211 := 
  lucas 6 [2, 5, 70921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr70921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr267624806162718883 : Nat.Prime 267624806162718883 := 
  lucas 3 [2, 3, 709211, 62892614977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr709211, pr62892614977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802874418488156681 : Extra.Classified 802874418488156681 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 267624806162718883] ⟨pr3, pr267624806162718883, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr444788483 : Nat.Prime 444788483 := 
  lucas 2 [2, 199, 859, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr859, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1089731783351 : Nat.Prime 1089731783351 := 
  lucas 14 [2, 5, 5, 7, 7, 444788483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr7, pr444788483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item804484681472826103 : Extra.Classified 804484681472826103 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 263, 401, 1089731783351] ⟨pr7, pr263, pr401, pr1089731783351, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr1567087 : Nat.Prime 1567087 := 
  lucas 3 [2, 3, 139, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr79987611949837 : Nat.Prime 79987611949837 := 
  lucas 2 [2, 2, 3, 17, 151, 1657, 1567087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr151, pr1657, pr1567087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item804595388603411407 : Extra.Classified 804595388603411407 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 479, 79987611949837] ⟨pr3, pr7, pr479, pr79987611949837, trivial⟩ (by decide +kernel)⟩
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr189653 : Nat.Prime 189653 := 
  lucas 2 [2, 2, 17, 2789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr2789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr796493 : Nat.Prime 796493 := 
  lucas 2 [2, 2, 173, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr173, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr133277 : Nat.Prime 133277 := 
  lucas 2 [2, 2, 11, 13, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1066217 : Nat.Prime 1066217 := 
  lucas 3 [2, 2, 2, 133277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr133277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item805299236487904349 : Extra.Classified 805299236487904349 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 189653, 796493, 1066217] ⟨pr5, pr189653, pr796493, pr1066217, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr2291197 : Nat.Prime 2291197 := 
  lucas 2 [2, 2, 3, 431, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr431, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13747183 : Nat.Prime 13747183 := 
  lucas 3 [2, 3, 2291197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2291197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3299 : Nat.Prime 3299 := by norm_num
theorem pr3083 : Nat.Prime 3083 := by norm_num
theorem pr443953 : Nat.Prime 443953 := 
  lucas 15 [2, 2, 2, 2, 3, 3, 3083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4439531 : Nat.Prime 4439531 := 
  lucas 2 [2, 5, 443953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr443953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58584051077 : Nat.Prime 58584051077 := 
  lucas 2 [2, 2, 3299, 4439531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3299, pr4439531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item805365671036866123 : Extra.Classified 805365671036866123 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [13747183, 58584051077] ⟨pr13747183, pr58584051077, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr18217 : Nat.Prime 18217 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr510077 : Nat.Prime 510077 := 
  lucas 2 [2, 2, 7, 18217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr18217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr10687 : Nat.Prime 10687 := 
  lucas 5 [2, 3, 13, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10902385799 : Nat.Prime 10902385799 := 
  lucas 7 [2, 10687, 510077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10687, pr510077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10727947626217 : Nat.Prime 10727947626217 := 
  lucas 5 [2, 2, 2, 3, 41, 10902385799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr10902385799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item805550859305008321 : Extra.Classified 805550859305008321 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 17, 631, 10727947626217] ⟨pr7, pr17, pr631, pr10727947626217, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr365797 : Nat.Prime 365797 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr36761 : Nat.Prime 36761 := 
  lucas 6 [2, 2, 2, 5, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73523 : Nat.Prime 73523 := 
  lucas 2 [2, 36761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr36761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr374967301 : Nat.Prime 374967301 := 
  lucas 2 [2, 2, 3, 5, 5, 17, 73523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr17, pr73523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr822971482823383 : Nat.Prime 822971482823383 := 
  lucas 3 [2, 3, 365797, 374967301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr365797, pr374967301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item805689081684091973 : Extra.Classified 805689081684091973 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 89, 822971482823383] ⟨pr11, pr89, pr822971482823383, trivial⟩ (by decide +kernel)⟩
theorem pr7243 : Nat.Prime 7243 := by norm_num
theorem pr159347 : Nat.Prime 159347 := 
  lucas 2 [2, 11, 7243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr7243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr956083 : Nat.Prime 956083 := 
  lucas 7 [2, 3, 159347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr159347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13883 : Nat.Prime 13883 := 
  lucas 2 [2, 11, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27767 : Nat.Prime 27767 := 
  lucas 5 [2, 13883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1907148629 : Nat.Prime 1907148629 := 
  lucas 2 [2, 2, 7, 11, 223, 27767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr223, pr27767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item807762825518471957 : Extra.Classified 807762825518471957 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [443, 956083, 1907148629] ⟨pr443, pr956083, pr1907148629, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr4493 : Nat.Prime 4493 := by norm_num
theorem pr26959 : Nat.Prime 26959 := 
  lucas 6 [2, 3, 4493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr2515351 : Nat.Prime 2515351 := 
  lucas 3 [2, 3, 5, 5, 41, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr41, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30184213 : Nat.Prime 30184213 := 
  lucas 2 [2, 2, 3, 2515351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2515351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161608008975826201 : Nat.Prime 161608008975826201 := 
  lucas 14 [2, 2, 2, 3, 5, 5, 331, 26959, 30184213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr331, pr26959, pr30184213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item808040044879131037 : Extra.Classified 808040044879131037 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 161608008975826201] ⟨pr5, pr161608008975826201, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr37447 : Nat.Prime 37447 := 
  lucas 3 [2, 3, 79, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224683 : Nat.Prime 224683 := 
  lucas 3 [2, 3, 37447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr315361 : Nat.Prime 315361 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1892167 : Nat.Prime 1892167 := 
  lucas 7 [2, 3, 315361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr315361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11988770113 : Nat.Prime 11988770113 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 3, 11, 1892167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr1892167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3596631033901 : Nat.Prime 3596631033901 := 
  lucas 6 [2, 2, 3, 5, 5, 11988770113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11988770113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item808101850589994767 : Extra.Classified 808101850589994767 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [224683, 3596631033901] ⟨pr224683, pr3596631033901, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19717 : Nat.Prime 19717 := 
  lucas 2 [2, 2, 3, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147877501 : Nat.Prime 147877501 := 
  lucas 6 [2, 2, 3, 5, 5, 5, 5, 19717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr19717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1774530013 : Nat.Prime 1774530013 := 
  lucas 2 [2, 2, 3, 147877501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr147877501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42588720313 : Nat.Prime 42588720313 := 
  lucas 5 [2, 2, 2, 3, 1774530013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1774530013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453638201723317 : Nat.Prime 1453638201723317 := 
  lucas 2 [2, 2, 7, 23, 53, 42588720313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr53, pr42588720313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item809676478359887573 : Extra.Classified 809676478359887573 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [557, 1453638201723317] ⟨pr557, pr1453638201723317, trivial⟩ (by decide +kernel)⟩
theorem pr2729 : Nat.Prime 2729 := by norm_num
theorem pr120077 : Nat.Prime 120077 := 
  lucas 2 [2, 2, 11, 2729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr2729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5227 : Nat.Prime 5227 := by norm_num
theorem pr5807 : Nat.Prime 5807 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1350231259477 : Nat.Prime 1350231259477 := 
  lucas 2 [2, 2, 3, 11, 337, 5227, 5807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr337, pr5227, pr5807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item810658594721098649 : Extra.Classified 810658594721098649 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 120077, 1350231259477] ⟨pr5, pr120077, pr1350231259477, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr63949 : Nat.Prime 63949 := 
  lucas 2 [2, 2, 3, 73, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr73, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr102503 : Nat.Prime 102503 := 
  lucas 5 [2, 53, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2097588591041 : Nat.Prime 2097588591041 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 63949, 102503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr63949, pr102503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item811273851413972381 : Extra.Classified 811273851413972381 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 103, 751, 2097588591041] ⟨pr5, pr103, pr751, pr2097588591041, trivial⟩ (by decide +kernel)⟩
theorem pr3739 : Nat.Prime 3739 := by norm_num
theorem pr14957 : Nat.Prime 14957 := 
  lucas 2 [2, 2, 3739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3709337 : Nat.Prime 3709337 := 
  lucas 3 [2, 2, 2, 31, 14957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr14957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13441 : Nat.Prime 13441 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr4292544643 : Nat.Prime 4292544643 := 
  lucas 7 [2, 3, 17, 31, 101, 13441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr31, pr101, pr13441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item812047228090020337 : Extra.Classified 812047228090020337 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 3709337, 4292544643] ⟨pr3, pr17, pr3709337, pr4292544643, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr23201 : Nat.Prime 23201 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr464021 : Nat.Prime 464021 := 
  lucas 2 [2, 2, 5, 23201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13383293683 : Nat.Prime 13383293683 := 
  lucas 2 [2, 3, 11, 19, 23, 464021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr23, pr464021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80299762099 : Nat.Prime 80299762099 := 
  lucas 2 [2, 3, 13383293683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13383293683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr321199048397 : Nat.Prime 321199048397 := 
  lucas 2 [2, 2, 80299762099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr80299762099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141327581294681 : Nat.Prime 141327581294681 := 
  lucas 3 [2, 2, 2, 5, 11, 321199048397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr321199048397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item812209609700532731 : Extra.Classified 812209609700532731 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 821, 141327581294681] ⟨pr7, pr821, pr141327581294681, trivial⟩ (by decide +kernel)⟩
theorem pr5233 : Nat.Prime 5233 := by norm_num
theorem pr41026721 : Nat.Prime 41026721 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 7, 7, 5233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr5233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr295363 : Nat.Prime 295363 := 
  lucas 3 [2, 3, 3, 61, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189032321 : Nat.Prime 189032321 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 295363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr295363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item814314510833191321 : Extra.Classified 814314510833191321 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 7, 41026721, 189032321] ⟨pr3, pr5, pr7, pr41026721, pr189032321, trivial⟩ (by decide +kernel)⟩
theorem pr5641 : Nat.Prime 5641 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr76487 : Nat.Prime 76487 := 
  lucas 5 [2, 167, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9790337 : Nat.Prime 9790337 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 76487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr76487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13647729779 : Nat.Prime 13647729779 := 
  lucas 2 [2, 17, 41, 9790337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr41, pr9790337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item815367661450243357 : Extra.Classified 815367661450243357 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 17, 89, 5641, 13647729779] ⟨pr7, pr17, pr89, pr5641, pr13647729779, trivial⟩ (by decide +kernel)⟩
theorem pr22777 : Nat.Prime 22777 := 
  lucas 7 [2, 2, 2, 3, 13, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10639 : Nat.Prime 10639 := 
  lucas 6 [2, 3, 3, 3, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr574507 : Nat.Prime 574507 := 
  lucas 2 [2, 3, 3, 3, 10639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr10639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10341127 : Nat.Prime 10341127 := 
  lucas 3 [2, 3, 3, 574507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr574507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr310233811 : Nat.Prime 310233811 := 
  lucas 3 [2, 3, 5, 10341127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr10341127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1861402867 : Nat.Prime 1861402867 := 
  lucas 2 [2, 3, 310233811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr310233811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1023771576851 : Nat.Prime 1023771576851 := 
  lucas 2 [2, 5, 5, 11, 1861402867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr11, pr1861402867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item816145582207732949 : Extra.Classified 816145582207732949 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 22777, 1023771576851] ⟨pr5, pr7, pr22777, pr1023771576851, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr4219 : Nat.Prime 4219 := by norm_num
theorem pr14859319 : Nat.Prime 14859319 := 
  lucas 3 [2, 3, 587, 4219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr587, pr4219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98641 : Nat.Prime 98641 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 5, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19925483 : Nat.Prime 19925483 := 
  lucas 2 [2, 101, 98641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr98641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item816290101103594321 : Extra.Classified 816290101103594321 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 919, 14859319, 19925483] ⟨pr3, pr919, pr14859319, pr19925483, trivial⟩ (by decide +kernel)⟩
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr2230513 : Nat.Prime 2230513 := 
  lucas 5 [2, 2, 2, 2, 3, 31, 1499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr1499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr8638697 : Nat.Prime 8638697 := 
  lucas 3 [2, 2, 2, 11, 89, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr89, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366418971953 : Nat.Prime 366418971953 := 
  lucas 3 [2, 2, 2, 2, 11, 241, 8638697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr241, pr8638697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item817302280387801891 : Extra.Classified 817302280387801891 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [2230513, 366418971953] ⟨pr2230513, pr366418971953, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr12071 : Nat.Prime 12071 := 
  lucas 11 [2, 5, 17, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr82387 : Nat.Prime 82387 := 
  lucas 2 [2, 3, 3, 23, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43757383441 : Nat.Prime 43757383441 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 2213, 82387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr2213, pr82387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item818174636674767787 : Extra.Classified 818174636674767787 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1549, 12071, 43757383441] ⟨pr1549, pr12071, pr43757383441, trivial⟩ (by decide +kernel)⟩
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr67801 : Nat.Prime 67801 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162417803193889 : Nat.Prime 162417803193889 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 11, 83, 151, 181, 67801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr83, pr151, pr181, pr67801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item818423310294006799 : Extra.Classified 818423310294006799 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5039, 162417803193889] ⟨pr5039, pr162417803193889, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr83639 : Nat.Prime 83639 := 
  lucas 19 [2, 19, 31, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr669113 : Nat.Prime 669113 := 
  lucas 3 [2, 2, 2, 83639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1927045441 : Nat.Prime 1927045441 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 669113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr669113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr79949261256209 : Nat.Prime 79949261256209 := 
  lucas 3 [2, 2, 2, 2, 2593, 1927045441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2593, pr1927045441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item819399978614894233 : Extra.Classified 819399978614894233 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [37, 277, 79949261256209] ⟨pr37, pr277, pr79949261256209, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [802845906140134973, 802874418488156681, 804484681472826103, 804595388603411407, 805299236487904349, 805365671036866123, 805550859305008321, 805689081684091973, 807762825518471957, 808040044879131037, 808101850589994767, 809676478359887573, 810658594721098649, 811273851413972381, 812047228090020337, 812209609700532731, 814314510833191321, 815367661450243357, 816145582207732949, 816290101103594321, 817302280387801891, 818174636674767787, 818423310294006799, 819399978614894233]
theorem checked : Safe Extra.Classified entries :=
  cons item802845906140134973 (
  cons item802874418488156681 (
  cons item804484681472826103 (
  cons item804595388603411407 (
  cons item805299236487904349 (
  cons item805365671036866123 (
  cons item805550859305008321 (
  cons item805689081684091973 (
  cons item807762825518471957 (
  cons item808040044879131037 (
  cons item808101850589994767 (
  cons item809676478359887573 (
  cons item810658594721098649 (
  cons item811273851413972381 (
  cons item812047228090020337 (
  cons item812209609700532731 (
  cons item814314510833191321 (
  cons item815367661450243357 (
  cons item816145582207732949 (
  cons item816290101103594321 (
  cons item817302280387801891 (
  cons item818174636674767787 (
  cons item818423310294006799 (
  cons item819399978614894233 (nil))))))))))))))))))))))))
end Sieve.Check15b39
