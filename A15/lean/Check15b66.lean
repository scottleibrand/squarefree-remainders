import Extra
namespace Sieve.Check15b66
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr26347 : Nat.Prime 26347 := 
  lucas 3 [2, 3, 4391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr492864107551 : Nat.Prime 492864107551 := 
  lucas 3 [2, 3, 5, 5, 311, 401, 26347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr311, pr401, pr26347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1182740291949255727 : Extra.Classified 1182740291949255727 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [71, 73, 463, 492864107551] ⟨pr71, pr73, pr463, pr492864107551, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr137029 : Nat.Prime 137029 := 
  lucas 10 [2, 2, 3, 19, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr243829 : Nat.Prime 243829 := 
  lucas 2 [2, 2, 3, 3, 13, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1458351439101569 : Nat.Prime 1458351439101569 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 11, 31, 137029, 243829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr31, pr137029, pr243829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1184181368550474029 : Nat.Prime 1184181368550474029 := 
  lucas 2 [2, 2, 7, 29, 1458351439101569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr29, pr1458351439101569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1184181368550474037 : Extra.Classified 1184181368550474037 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [1184181368550474029] ⟨pr1184181368550474029, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr1472953 : Nat.Prime 1472953 := 
  lucas 5 [2, 2, 2, 3, 13, 4721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr4721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr215737534099 : Nat.Prime 215737534099 := 
  lucas 14 [2, 3, 3, 79, 103, 1472953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr79, pr103, pr1472953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr5559556253731231 : Nat.Prime 5559556253731231 := 
  lucas 3 [2, 3, 5, 859, 215737534099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr859, pr215737534099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1184185482044753227 : Extra.Classified 1184185482044753227 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 71, 5559556253731231] ⟨pr3, pr71, pr5559556253731231, trivial⟩ (by decide +kernel)⟩
theorem pr37633 : Nat.Prime 37633 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18967033 : Nat.Prime 18967033 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 37633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr37633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr52289 : Nat.Prime 52289 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr20823257627 : Nat.Prime 20823257627 := 
  lucas 2 [2, 83, 2399, 52289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr2399, pr52289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1184866243736434121 : Extra.Classified 1184866243736434121 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 18967033, 20823257627] ⟨pr3, pr18967033, pr20823257627, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr19139 : Nat.Prime 19139 := 
  lucas 2 [2, 7, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr39847 : Nat.Prime 39847 := 
  lucas 5 [2, 3, 29, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1383413963663 : Nat.Prime 1383413963663 := 
  lucas 5 [2, 907, 19139, 39847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr907, pr19139, pr39847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1185230229470530121 : Extra.Classified 1185230229470530121 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 347, 823, 1383413963663] ⟨pr3, pr347, pr823, pr1383413963663, trivial⟩ (by decide +kernel)⟩
theorem pr53353 : Nat.Prime 53353 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr219679 : Nat.Prime 219679 := 
  lucas 6 [2, 3, 19, 41, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr41, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr101204027 : Nat.Prime 101204027 := 
  lucas 5 [2, 7, 11, 17, 29, 31, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr17, pr29, pr31, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1186165207713565741 : Extra.Classified 1186165207713565741 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [53353, 219679, 101204027] ⟨pr53353, pr219679, pr101204027, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr13421 : Nat.Prime 13421 := 
  lucas 10 [2, 2, 5, 11, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93007531 : Nat.Prime 93007531 := 
  lucas 3 [2, 3, 3, 5, 7, 11, 13421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr13421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr29033 : Nat.Prime 29033 := 
  lucas 3 [2, 2, 2, 19, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr12772023163 : Nat.Prime 12772023163 := 
  lucas 3 [2, 3, 157, 467, 29033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr467, pr29033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1187894340265440557 : Extra.Classified 1187894340265440557 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [93007531, 12772023163] ⟨pr93007531, pr12772023163, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr80621 : Nat.Prime 80621 := 
  lucas 2 [2, 2, 5, 29, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr26203 : Nat.Prime 26203 := 
  lucas 3 [2, 3, 11, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157219 : Nat.Prime 157219 := 
  lucas 2 [2, 3, 26203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr26203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr6248167 : Nat.Prime 6248167 := 
  lucas 5 [2, 3, 29, 149, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr149, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1187947090324543007 : Extra.Classified 1187947090324543007 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 80621, 157219, 6248167] ⟨pr3, pr5, pr80621, pr157219, pr6248167, trivial⟩ (by decide +kernel)⟩
theorem pr955261 : Nat.Prime 955261 := 
  lucas 7 [2, 2, 3, 3, 3, 5, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr270217 : Nat.Prime 270217 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 3, 3, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr1243782910169 : Nat.Prime 1243782910169 := 
  lucas 3 [2, 2, 2, 457, 1259, 270217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr457, pr1259, pr270217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1188137306550949141 : Extra.Classified 1188137306550949141 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [955261, 1243782910169] ⟨pr955261, pr1243782910169, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr572281 : Nat.Prime 572281 := 
  lucas 7 [2, 2, 2, 3, 5, 19, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr19, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68161 : Nat.Prime 68161 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 5, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191396089 : Nat.Prime 191396089 := 
  lucas 14 [2, 2, 2, 3, 3, 3, 13, 68161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr68161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33955027014792791 : Nat.Prime 33955027014792791 := 
  lucas 13 [2, 5, 31, 572281, 191396089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr572281, pr191396089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1188425945517747941 : Extra.Classified 1188425945517747941 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 33955027014792791] ⟨pr5, pr7, pr33955027014792791, trivial⟩ (by decide +kernel)⟩
theorem pr3727 : Nat.Prime 3727 := by norm_num
theorem pr559051 : Nat.Prime 559051 := 
  lucas 2 [2, 3, 5, 5, 3727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr3727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr1304803 : Nat.Prime 1304803 := 
  lucas 2 [2, 3, 3, 3, 73, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr73, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29123202961 : Nat.Prime 29123202961 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 31, 1304803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr31, pr1304803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1188538968914150807 : Extra.Classified 1188538968914150807 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [73, 559051, 29123202961] ⟨pr73, pr559051, pr29123202961, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr12598711 : Nat.Prime 12598711 := 
  lucas 3 [2, 3, 5, 19, 23, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr23, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2166978293 : Nat.Prime 2166978293 := 
  lucas 2 [2, 2, 43, 12598711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr12598711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1189668770691161377 : Extra.Classified 1189668770691161377 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 31, 37, 101, 677, 2166978293] ⟨pr7, pr31, pr37, pr101, pr677, pr2166978293, trivial⟩ (by decide +kernel)⟩
theorem pr5261 : Nat.Prime 5261 := by norm_num
theorem pr42089 : Nat.Prime 42089 := 
  lucas 3 [2, 2, 2, 5261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr797009 : Nat.Prime 797009 := 
  lucas 3 [2, 2, 2, 2, 109, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr109, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35496451 : Nat.Prime 35496451 := 
  lucas 2 [2, 3, 3, 5, 5, 11, 71, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr11, pr71, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1190739516623918507 : Extra.Classified 1190739516623918507 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [42089, 797009, 35496451] ⟨pr42089, pr797009, pr35496451, trivial⟩ (by decide +kernel)⟩
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr112741 : Nat.Prime 112741 := 
  lucas 2 [2, 2, 3, 5, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79595147 : Nat.Prime 79595147 := 
  lucas 2 [2, 353, 112741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr353, pr112741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7583 : Nat.Prime 7583 := by norm_num
theorem pr31385639984453 : Nat.Prime 31385639984453 := 
  lucas 2 [2, 2, 13, 7583, 79595147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr7583, pr79595147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1191681364569704149 : Extra.Classified 1191681364569704149 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [43, 883, 31385639984453] ⟨pr43, pr883, pr31385639984453, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr94837 : Nat.Prime 94837 := 
  lucas 2 [2, 2, 3, 7, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1517393 : Nat.Prime 1517393 := 
  lucas 3 [2, 2, 2, 2, 94837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr94837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54626149 : Nat.Prime 54626149 := 
  lucas 2 [2, 2, 3, 3, 1517393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1517393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr140527 : Nat.Prime 140527 := 
  lucas 5 [2, 3, 3, 37, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69701393 : Nat.Prime 69701393 := 
  lucas 3 [2, 2, 2, 2, 31, 140527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr140527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1191753346691499853 : Extra.Classified 1191753346691499853 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [313, 54626149, 69701393] ⟨pr313, pr54626149, pr69701393, trivial⟩ (by decide +kernel)⟩
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr50077 : Nat.Prime 50077 := 
  lucas 2 [2, 2, 3, 3, 13, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr574939 : Nat.Prime 574939 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1191927498994134577 : Nat.Prime 1191927498994134577 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 61, 1571, 50077, 574939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr61, pr1571, pr50077, pr574939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1191927498994138673 : Extra.Classified 1191927498994138673 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1191927498994134577] ⟨pr1191927498994134577, trivial⟩ (by decide +kernel)⟩
theorem pr7159 : Nat.Prime 7159 := by norm_num
theorem pr15959 : Nat.Prime 15959 := 
  lucas 11 [2, 79, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr819799 : Nat.Prime 819799 := 
  lucas 3 [2, 3, 7, 131, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr131, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1192603722123571339 : Extra.Classified 1192603722123571339 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 17, 107, 7159, 15959, 819799] ⟨pr7, pr17, pr107, pr7159, pr15959, pr819799, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr28450381647463 : Nat.Prime 28450381647463 := 
  lucas 3 [2, 3, 107, 139, 263, 401, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107, pr139, pr263, pr401, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1192611548280001529 : Extra.Classified 1192611548280001529 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 89, 157, 28450381647463] ⟨pr3, pr89, pr157, pr28450381647463, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr49559 : Nat.Prime 49559 := 
  lucas 11 [2, 71, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11717 : Nat.Prime 11717 := 
  lucas 2 [2, 2, 29, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr210907 : Nat.Prime 210907 := 
  lucas 2 [2, 3, 3, 11717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr137831 : Nat.Prime 137831 := 
  lucas 7 [2, 5, 7, 11, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1653973 : Nat.Prime 1653973 := 
  lucas 5 [2, 2, 3, 137831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr137831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1192864283614193789 : Extra.Classified 1192864283614193789 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 23, 49559, 210907, 1653973] ⟨pr3, pr23, pr49559, pr210907, pr1653973, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr24223 : Nat.Prime 24223 := 
  lucas 3 [2, 3, 11, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr209977 : Nat.Prime 209977 := 
  lucas 5 [2, 2, 2, 3, 13, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217781 : Nat.Prime 217781 := 
  lucas 2 [2, 2, 5, 10889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr10889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1192985998712433839 : Extra.Classified 1192985998712433839 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 359, 24223, 209977, 217781] ⟨pr3, pr359, pr24223, pr209977, pr217781, trivial⟩ (by decide +kernel)⟩
theorem pr109063 : Nat.Prime 109063 := 
  lucas 6 [2, 3, 3, 73, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr73, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr436253 : Nat.Prime 436253 := 
  lucas 2 [2, 2, 109063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr109063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr516619 : Nat.Prime 516619 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6199429 : Nat.Prime 6199429 := 
  lucas 6 [2, 2, 3, 516619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr516619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1194004791253108829 : Extra.Classified 1194004791253108829 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 11, 23, 349, 436253, 6199429] ⟨pr5, pr11, pr23, pr349, pr436253, pr6199429, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr165311 : Nat.Prime 165311 := 
  lucas 19 [2, 5, 61, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991867 : Nat.Prime 991867 := 
  lucas 3 [2, 3, 165311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr165311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13235473249 : Nat.Prime 13235473249 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 139, 991867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr139, pr991867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15525739540006961 : Nat.Prime 15525739540006961 := 
  lucas 7 [2, 2, 2, 2, 5, 11, 31, 43, 13235473249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr31, pr43, pr13235473249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1195481944580552381 : Extra.Classified 1195481944580552381 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 11, 15525739540006961] ⟨pr7, pr11, pr15525739540006961, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr57829 : Nat.Prime 57829 := 
  lucas 10 [2, 2, 3, 61, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr61, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3361 : Nat.Prime 3361 := by norm_num
theorem pr1057525207 : Nat.Prime 1057525207 := 
  lucas 3 [2, 3, 229, 229, 3361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr229, pr229, pr3361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10575252071 : Nat.Prime 10575252071 := 
  lucas 13 [2, 5, 1057525207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1057525207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7338675024166309 : Nat.Prime 7338675024166309 := 
  lucas 2 [2, 2, 3, 57829, 10575252071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr57829, pr10575252071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1196204028939108623 : Extra.Classified 1196204028939108623 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [163, 7338675024166309] ⟨pr163, pr7338675024166309, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr28447 : Nat.Prime 28447 := 
  lucas 3 [2, 3, 11, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr163729 : Nat.Prime 163729 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr618929 : Nat.Prime 618929 := 
  lucas 3 [2, 2, 2, 2, 101, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr101, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1196330047771256833 : Extra.Classified 1196330047771256833 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 83, 28447, 163729, 618929] ⟨pr5, pr83, pr28447, pr163729, pr618929, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1182740291949255727, 1184181368550474037, 1184185482044753227, 1184866243736434121, 1185230229470530121, 1186165207713565741, 1187894340265440557, 1187947090324543007, 1188137306550949141, 1188425945517747941, 1188538968914150807, 1189668770691161377, 1190739516623918507, 1191681364569704149, 1191753346691499853, 1191927498994138673, 1192603722123571339, 1192611548280001529, 1192864283614193789, 1192985998712433839, 1194004791253108829, 1195481944580552381, 1196204028939108623, 1196330047771256833]
theorem checked : Safe Extra.Classified entries :=
  cons item1182740291949255727 (
  cons item1184181368550474037 (
  cons item1184185482044753227 (
  cons item1184866243736434121 (
  cons item1185230229470530121 (
  cons item1186165207713565741 (
  cons item1187894340265440557 (
  cons item1187947090324543007 (
  cons item1188137306550949141 (
  cons item1188425945517747941 (
  cons item1188538968914150807 (
  cons item1189668770691161377 (
  cons item1190739516623918507 (
  cons item1191681364569704149 (
  cons item1191753346691499853 (
  cons item1191927498994138673 (
  cons item1192603722123571339 (
  cons item1192611548280001529 (
  cons item1192864283614193789 (
  cons item1192985998712433839 (
  cons item1194004791253108829 (
  cons item1195481944580552381 (
  cons item1196204028939108623 (
  cons item1196330047771256833 (nil))))))))))))))))))))))))
end Sieve.Check15b66
