import Extra
namespace Sieve.Check15b45
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr3001 : Nat.Prime 3001 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr50651 : Nat.Prime 50651 := 
  lucas 2 [2, 5, 5, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294282311 : Nat.Prime 294282311 := 
  lucas 11 [2, 5, 7, 83, 50651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr83, pr50651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item888916075717918637 : Extra.Classified 888916075717918637 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 31, 79, 137, 3001, 294282311] ⟨pr3, pr31, pr79, pr137, pr3001, pr294282311, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr8647 : Nat.Prime 8647 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr56359 : Nat.Prime 56359 := 
  lucas 3 [2, 3, 3, 31, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr145807 : Nat.Prime 145807 := 
  lucas 3 [2, 3, 19, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item889136740985836639 : Extra.Classified 889136740985836639 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 43, 97, 8647, 56359, 145807] ⟨pr3, pr43, pr97, pr8647, pr56359, pr145807, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr33827 : Nat.Prime 33827 := 
  lucas 2 [2, 13, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10824641 : Nat.Prime 10824641 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 33827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr33827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86597129 : Nat.Prime 86597129 := 
  lucas 3 [2, 2, 2, 10824641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10824641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039165549 : Nat.Prime 1039165549 := 
  lucas 14 [2, 2, 3, 86597129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr86597129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22861642079 : Nat.Prime 22861642079 := 
  lucas 11 [2, 11, 1039165549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1039165549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33789506992763 : Nat.Prime 33789506992763 := 
  lucas 2 [2, 739, 22861642079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr739, pr22861642079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52373735838782651 : Nat.Prime 52373735838782651 := 
  lucas 2 [2, 5, 5, 31, 33789506992763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr31, pr33789506992763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item890353509259305071 : Extra.Classified 890353509259305071 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [17, 52373735838782651] ⟨pr17, pr52373735838782651, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr25895497 : Nat.Prime 25895497 := 
  lucas 14 [2, 2, 2, 3, 11, 47, 2087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr47, pr2087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr826750979449687 : Nat.Prime 826750979449687 := 
  lucas 5 [2, 3, 3, 23, 67, 1151, 25895497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr67, pr1151, pr25895497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item890410804867313923 : Extra.Classified 890410804867313923 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 359, 826750979449687] ⟨pr3, pr359, pr826750979449687, trivial⟩ (by decide +kernel)⟩
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr5753401 : Nat.Prime 5753401 := 
  lucas 7 [2, 2, 2, 3, 5, 5, 43, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr43, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283987873361 : Nat.Prime 283987873361 := 
  lucas 3 [2, 2, 2, 2, 5, 617, 5753401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr617, pr5753401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item890600454241637539 : Extra.Classified 890600454241637539 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1669, 1879, 283987873361] ⟨pr1669, pr1879, pr283987873361, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr8740993 : Nat.Prime 8740993 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 13, 17, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr17, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8747 : Nat.Prime 8747 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr16319 : Nat.Prime 16319 := 
  lucas 7 [2, 41, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42422119053176267 : Nat.Prime 42422119053176267 := 
  lucas 2 [2, 17, 8747, 16319, 8740993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr8747, pr16319, pr8740993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item890864500116701623 : Extra.Classified 890864500116701623 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 42422119053176267] ⟨pr3, pr7, pr42422119053176267, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr66275483 : Nat.Prime 66275483 := 
  lucas 5 [2, 7, 13, 241, 1511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr241, pr1511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item891091972547113927 : Extra.Classified 891091972547113927 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 37, 2357, 3023, 66275483] ⟨pr3, pr17, pr37, pr2357, pr3023, pr66275483, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr146011 : Nat.Prime 146011 := 
  lucas 2 [2, 3, 5, 31, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr8145569 : Nat.Prime 8145569 := 
  lucas 3 [2, 2, 2, 2, 2, 457, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr457, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item891775084622578591 : Extra.Classified 891775084622578591 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7, 37, 193, 146011, 8145569] ⟨pr3, pr5, pr7, pr37, pr193, pr146011, pr8145569, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr139487 : Nat.Prime 139487 := 
  lucas 5 [2, 97, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3491 : Nat.Prime 3491 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr29867 : Nat.Prime 29867 := 
  lucas 2 [2, 109, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2502376729 : Nat.Prime 2502376729 := 
  lucas 7 [2, 2, 2, 3, 3491, 29867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3491, pr29867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item891820253248948829 : Extra.Classified 891820253248948829 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 73, 139487, 2502376729] ⟨pr5, pr7, pr73, pr139487, pr2502376729, trivial⟩ (by decide +kernel)⟩
theorem pr9293 : Nat.Prime 9293 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr33287 : Nat.Prime 33287 := 
  lucas 5 [2, 11, 17, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5867 : Nat.Prime 5867 := by norm_num
theorem pr352021 : Nat.Prime 352021 := 
  lucas 2 [2, 2, 3, 5, 5867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14080841 : Nat.Prime 14080841 := 
  lucas 3 [2, 2, 2, 5, 352021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr352021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item892921024151169367 : Extra.Classified 892921024151169367 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 41, 9293, 33287, 14080841] ⟨pr5, pr41, pr9293, pr33287, pr14080841, trivial⟩ (by decide +kernel)⟩
theorem pr2436409 : Nat.Prime 2436409 := 
  lucas 11 [2, 2, 2, 3, 3, 13, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr585205950529 : Nat.Prime 585205950529 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 139, 2436409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr139, pr2436409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10065542349098801 : Nat.Prime 10065542349098801 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 43, 585205950529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr43, pr585205950529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item895833269069809673 : Extra.Classified 895833269069809673 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [89, 10065542349098801] ⟨pr89, pr10065542349098801, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr278051 : Nat.Prime 278051 := 
  lucas 2 [2, 5, 5, 67, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr67, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr390083 : Nat.Prime 390083 := 
  lucas 2 [2, 7, 11, 17, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr17, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3523229657 : Nat.Prime 3523229657 := 
  lucas 3 [2, 2, 2, 1129, 390083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1129, pr390083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item896368339363033937 : Extra.Classified 896368339363033937 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 61, 278051, 3523229657] ⟨pr3, pr5, pr61, pr278051, pr3523229657, trivial⟩ (by decide +kernel)⟩
theorem pr7879 : Nat.Prime 7879 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr10069 : Nat.Prime 10069 := 
  lucas 2 [2, 2, 3, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55882951 : Nat.Prime 55882951 := 
  lucas 3 [2, 3, 5, 5, 37, 10069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr37, pr10069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr424822193503 : Nat.Prime 424822193503 := 
  lucas 3 [2, 3, 7, 181, 55882951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr181, pr55882951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699288774013 : Nat.Prime 1699288774013 := 
  lucas 2 [2, 2, 424822193503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr424822193503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item897042648780045121 : Extra.Classified 897042648780045121 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [67, 7879, 1699288774013] ⟨pr67, pr7879, pr1699288774013, trivial⟩ (by decide +kernel)⟩
theorem pr9547 : Nat.Prime 9547 := by norm_num
theorem pr38189 : Nat.Prime 38189 := 
  lucas 2 [2, 2, 9547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr7417 : Nat.Prime 7417 := by norm_num
theorem pr29669 : Nat.Prime 29669 := 
  lucas 2 [2, 2, 7417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr495828329 : Nat.Prime 495828329 := 
  lucas 3 [2, 2, 2, 2089, 29669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2089, pr29669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23502262794601 : Nat.Prime 23502262794601 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 79, 495828329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr79, pr495828329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item897527913863017621 : Extra.Classified 897527913863017621 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [38189, 23502262794601] ⟨pr38189, pr23502262794601, trivial⟩ (by decide +kernel)⟩
theorem pr530401 : Nat.Prime 530401 := 
  lucas 23 [2, 2, 2, 2, 2, 3, 5, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr70379 : Nat.Prime 70379 := 
  lucas 6 [2, 7, 11, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47435447 : Nat.Prime 47435447 := 
  lucas 5 [2, 337, 70379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr337, pr70379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17456244497 : Nat.Prime 17456244497 := 
  lucas 3 [2, 2, 2, 2, 23, 47435447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr47435447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898104525132971857 : Extra.Classified 898104525132971857 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [97, 530401, 17456244497] ⟨pr97, pr530401, pr17456244497, trivial⟩ (by decide +kernel)⟩
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr5714347 : Nat.Prime 5714347 := 
  lucas 2 [2, 3, 11, 11, 17, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr17, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22857389 : Nat.Prime 22857389 := 
  lucas 2 [2, 2, 5714347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5714347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3151439 : Nat.Prime 3151439 := 
  lucas 7 [2, 37, 37, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr37, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr864404005593253 : Nat.Prime 864404005593253 := 
  lucas 2 [2, 2, 3, 3151439, 22857389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3151439, pr22857389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898115761811390123 : Extra.Classified 898115761811390123 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1039, 864404005593253] ⟨pr1039, pr864404005593253, trivial⟩ (by decide +kernel)⟩
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr162011 : Nat.Prime 162011 := 
  lucas 2 [2, 5, 17, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1296089 : Nat.Prime 1296089 := 
  lucas 3 [2, 2, 2, 162011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr162011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr1710689 : Nat.Prime 1710689 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 7, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40762297493 : Nat.Prime 40762297493 := 
  lucas 2 [2, 2, 7, 23, 37, 1710689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr37, pr1710689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898136611721882941 : Extra.Classified 898136611721882941 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 1296089, 40762297493] ⟨pr17, pr1296089, pr40762297493, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr28183 : Nat.Prime 28183 := 
  lucas 3 [2, 3, 7, 11, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr249143 : Nat.Prime 249143 := 
  lucas 5 [2, 43, 2897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr2897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53378181678739 : Nat.Prime 53378181678739 := 
  lucas 3 [2, 3, 7, 181, 28183, 249143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr181, pr28183, pr249143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898194663108142177 : Extra.Classified 898194663108142177 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 71, 79, 53378181678739] ⟨pr3, pr71, pr79, pr53378181678739, trivial⟩ (by decide +kernel)⟩
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr5949431 : Nat.Prime 5949431 := 
  lucas 11 [2, 5, 311, 1913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr311, pr1913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr14923 : Nat.Prime 14923 := 
  lucas 2 [2, 3, 3, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr56207 : Nat.Prime 56207 := 
  lucas 5 [2, 157, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30195974197 : Nat.Prime 30195974197 := 
  lucas 22 [2, 2, 3, 3, 14923, 56207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr14923, pr56207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898244324814160559 : Extra.Classified 898244324814160559 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 5949431, 30195974197] ⟨pr5, pr5949431, pr30195974197, trivial⟩ (by decide +kernel)⟩
theorem pr11941 : Nat.Prime 11941 := 
  lucas 10 [2, 2, 3, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71647 : Nat.Prime 71647 := 
  lucas 3 [2, 3, 11941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11176933 : Nat.Prime 11176933 := 
  lucas 2 [2, 2, 3, 13, 71647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr71647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr581200517 : Nat.Prime 581200517 := 
  lucas 2 [2, 2, 13, 11176933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr11176933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39799 : Nat.Prime 39799 := 
  lucas 3 [2, 3, 3, 3, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3469679906412451 : Nat.Prime 3469679906412451 := 
  lucas 22 [2, 3, 5, 5, 39799, 581200517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr39799, pr581200517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item898647095760824873 : Extra.Classified 898647095760824873 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 37, 3469679906412451] ⟨pr7, pr37, pr3469679906412451, trivial⟩ (by decide +kernel)⟩
theorem pr4481 : Nat.Prime 4481 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr19486133 : Nat.Prime 19486133 := 
  lucas 2 [2, 2, 101, 139, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr101, pr139, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2907954599857 : Nat.Prime 2907954599857 := 
  lucas 7 [2, 2, 2, 2, 3, 3109, 19486133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3109, pr19486133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item899107574775186037 : Extra.Classified 899107574775186037 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 23, 4481, 2907954599857] ⟨pr3, pr23, pr4481, pr2907954599857, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr6760717 : Nat.Prime 6760717 := 
  lucas 2 [2, 2, 3, 383, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr383, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr71352607219 : Nat.Prime 71352607219 := 
  lucas 2 [2, 3, 1759, 6760717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1759, pr6760717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45665668620161 : Nat.Prime 45665668620161 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 71352607219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr71352607219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273994011720967 : Nat.Prime 273994011720967 := 
  lucas 3 [2, 3, 45665668620161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr45665668620161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1643964070325803 : Nat.Prime 1643964070325803 := 
  lucas 3 [2, 3, 273994011720967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr273994011720967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item899248346468214257 : Extra.Classified 899248346468214257 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [547, 1643964070325803] ⟨pr547, pr1643964070325803, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr4373 : Nat.Prime 4373 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr590408881 : Nat.Prime 590408881 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 83, 107, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr83, pr107, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item899408320060394873 : Extra.Classified 899408320060394873 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 151, 769, 4373, 590408881] ⟨pr3, pr151, pr769, pr4373, pr590408881, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr10331 : Nat.Prime 10331 := 
  lucas 2 [2, 5, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63803 : Nat.Prime 63803 := 
  lucas 2 [2, 19, 23, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr23, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127607 : Nat.Prime 127607 := 
  lucas 5 [2, 63803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr63803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101830387 : Nat.Prime 101830387 := 
  lucas 3 [2, 3, 7, 19, 127607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr127607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item899631379030790099 : Extra.Classified 899631379030790099 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 53, 461, 10331, 101830387] ⟨pr5, pr7, pr53, pr461, pr10331, pr101830387, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [888916075717918637, 889136740985836639, 890353509259305071, 890410804867313923, 890600454241637539, 890864500116701623, 891091972547113927, 891775084622578591, 891820253248948829, 892921024151169367, 895833269069809673, 896368339363033937, 897042648780045121, 897527913863017621, 898104525132971857, 898115761811390123, 898136611721882941, 898194663108142177, 898244324814160559, 898647095760824873, 899107574775186037, 899248346468214257, 899408320060394873, 899631379030790099]
theorem checked : Safe Extra.Classified entries :=
  cons item888916075717918637 (
  cons item889136740985836639 (
  cons item890353509259305071 (
  cons item890410804867313923 (
  cons item890600454241637539 (
  cons item890864500116701623 (
  cons item891091972547113927 (
  cons item891775084622578591 (
  cons item891820253248948829 (
  cons item892921024151169367 (
  cons item895833269069809673 (
  cons item896368339363033937 (
  cons item897042648780045121 (
  cons item897527913863017621 (
  cons item898104525132971857 (
  cons item898115761811390123 (
  cons item898136611721882941 (
  cons item898194663108142177 (
  cons item898244324814160559 (
  cons item898647095760824873 (
  cons item899107574775186037 (
  cons item899248346468214257 (
  cons item899408320060394873 (
  cons item899631379030790099 (nil))))))))))))))))))))))))
end Sieve.Check15b45
