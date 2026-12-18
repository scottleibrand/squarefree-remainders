import Extra
namespace Sieve.Check15b70
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr10691 : Nat.Prime 10691 := 
  lucas 2 [2, 5, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr28909 : Nat.Prime 28909 := 
  lucas 2 [2, 2, 3, 3, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr16083800832761 : Nat.Prime 16083800832761 := 
  lucas 3 [2, 2, 2, 5, 1301, 10691, 28909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1301, pr10691, pr28909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr1240640061035852497 : Nat.Prime 1240640061035852497 := 
  lucas 5 [2, 2, 2, 2, 3, 1607, 16083800832761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1607, pr16083800832761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1240640061035853521 : Extra.Classified 1240640061035853521 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1240640061035852497] ⟨pr1240640061035852497, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2393 : Nat.Prime 2393 := by norm_num
theorem pr148367 : Nat.Prime 148367 := 
  lucas 5 [2, 31, 2393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr2393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31727 : Nat.Prime 31727 := 
  lucas 5 [2, 29, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3045793 : Nat.Prime 3045793 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 31727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr31727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36549517 : Nat.Prime 36549517 := 
  lucas 2 [2, 2, 3, 3045793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3045793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1241455482978963221 : Extra.Classified 1241455482978963221 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 31, 211, 148367, 36549517] ⟨pr5, pr7, pr31, pr211, pr148367, pr36549517, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr85297 : Nat.Prime 85297 := 
  lucas 15 [2, 2, 2, 2, 3, 1777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2900099 : Nat.Prime 2900099 := 
  lucas 2 [2, 17, 85297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr85297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4930168301 : Nat.Prime 4930168301 := 
  lucas 2 [2, 2, 5, 5, 17, 2900099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17, pr2900099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr8009561282141203 : Nat.Prime 8009561282141203 := 
  lucas 5 [2, 3, 7, 47, 823, 4930168301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr47, pr823, pr4930168301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1241481998731886977 : Extra.Classified 1241481998731886977 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 31, 8009561282141203] ⟨pr5, pr31, pr8009561282141203, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr6163 : Nat.Prime 6163 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1170971 : Nat.Prime 1170971 := 
  lucas 2 [2, 5, 19, 6163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr6163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr11311 : Nat.Prime 11311 := 
  lucas 3 [2, 3, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67867 : Nat.Prime 67867 := 
  lucas 2 [2, 3, 11311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr46101781633 : Nat.Prime 46101781633 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 29, 61, 67867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr61, pr67867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1241628534833256173 : Extra.Classified 1241628534833256173 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [23, 1170971, 46101781633] ⟨pr23, pr1170971, pr46101781633, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr51613 : Nat.Prime 51613 := 
  lucas 2 [2, 2, 3, 11, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr188857 : Nat.Prime 188857 := 
  lucas 5 [2, 2, 2, 3, 3, 43, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr43, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76675943 : Nat.Prime 76675943 := 
  lucas 5 [2, 7, 29, 188857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr188857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81583203353 : Nat.Prime 81583203353 := 
  lucas 3 [2, 2, 2, 7, 19, 76675943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr19, pr76675943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1242172393024224757 : Extra.Classified 1242172393024224757 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 59, 51613, 81583203353] ⟨pr5, pr59, pr51613, pr81583203353, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr53551 : Nat.Prime 53551 := 
  lucas 3 [2, 3, 3, 5, 5, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6063419 : Nat.Prime 6063419 := 
  lucas 2 [2, 281, 10789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr281, pr10789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84887867 : Nat.Prime 84887867 := 
  lucas 2 [2, 7, 6063419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6063419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr20882415283 : Nat.Prime 20882415283 := 
  lucas 3 [2, 3, 41, 84887867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr84887867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1242402659330949659 : Extra.Classified 1242402659330949659 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 101, 53551, 20882415283] ⟨pr11, pr101, pr53551, pr20882415283, trivial⟩ (by decide +kernel)⟩
theorem pr7057 : Nat.Prime 7057 := by norm_num
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr14683 : Nat.Prime 14683 := 
  lucas 3 [2, 3, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr23797171 : Nat.Prime 23797171 := 
  lucas 3 [2, 3, 3, 5, 79, 3347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr79, pr3347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1397655447173 : Nat.Prime 1397655447173 := 
  lucas 2 [2, 2, 14683, 23797171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr14683, pr23797171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58701528781267 : Nat.Prime 58701528781267 := 
  lucas 3 [2, 3, 7, 1397655447173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1397655447173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1242770065828203721 : Extra.Classified 1242770065828203721 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7057, 58701528781267] ⟨pr3, pr7057, pr58701528781267, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr16829 : Nat.Prime 16829 := 
  lucas 2 [2, 2, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr504871 : Nat.Prime 504871 := 
  lucas 6 [2, 3, 5, 16829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr16829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83808587 : Nat.Prime 83808587 := 
  lucas 2 [2, 83, 504871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr504871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26488877241569 : Nat.Prime 26488877241569 := 
  lucas 11 [2, 2, 2, 2, 2, 7, 17, 83, 83808587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr17, pr83, pr83808587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1243626297614423237 : Extra.Classified 1243626297614423237 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 19, 353, 26488877241569] ⟨pr7, pr19, pr353, pr26488877241569, trivial⟩ (by decide +kernel)⟩
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr167809 : Nat.Prime 167809 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr111485922859 : Nat.Prime 111485922859 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 1367, 167809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr1367, pr167809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1244451468694609379 : Extra.Classified 1244451468694609379 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 1049, 3547, 111485922859] ⟨pr3, pr1049, pr3547, pr111485922859, trivial⟩ (by decide +kernel)⟩
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr51971 : Nat.Prime 51971 := 
  lucas 2 [2, 5, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9319 : Nat.Prime 9319 := by norm_num
theorem pr316847 : Nat.Prime 316847 := 
  lucas 10 [2, 17, 9319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr9319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr75593359 : Nat.Prime 75593359 := 
  lucas 6 [2, 3, 3, 3, 229, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr229, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1244784914650246979 : Extra.Classified 1244784914650246979 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [51971, 316847, 75593359] ⟨pr51971, pr316847, pr75593359, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr19373 : Nat.Prime 19373 := 
  lucas 2 [2, 2, 29, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38747 : Nat.Prime 38747 := 
  lucas 2 [2, 19373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4931 : Nat.Prime 4931 := by norm_num
theorem pr97967 : Nat.Prime 97967 := 
  lucas 5 [2, 11, 61, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr61, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4591147432609 : Nat.Prime 4591147432609 := 
  lucas 14 [2, 2, 2, 2, 2, 3, 3, 3, 11, 4931, 97967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr4931, pr97967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1245252326999106973 : Extra.Classified 1245252326999106973 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 38747, 4591147432609] ⟨pr7, pr38747, pr4591147432609, trivial⟩ (by decide +kernel)⟩
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr1373777 : Nat.Prime 1373777 := 
  lucas 3 [2, 2, 2, 2, 19, 4519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr4519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35718203 : Nat.Prime 35718203 := 
  lucas 2 [2, 13, 1373777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1373777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8997869 : Nat.Prime 8997869 := 
  lucas 2 [2, 2, 11, 19, 47, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19, pr47, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11625246749 : Nat.Prime 11625246749 := 
  lucas 2 [2, 2, 17, 19, 8997869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr8997869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1245698769917616149 : Extra.Classified 1245698769917616149 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 35718203, 11625246749] ⟨pr3, pr35718203, pr11625246749, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr9642839 : Nat.Prime 9642839 := 
  lucas 13 [2, 1759, 2741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1759, pr2741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44858487029 : Nat.Prime 44858487029 := 
  lucas 2 [2, 2, 1163, 9642839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1163, pr9642839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr628018818407 : Nat.Prime 628018818407 := 
  lucas 5 [2, 7, 44858487029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr44858487029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80386408756097 : Nat.Prime 80386408756097 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 628018818407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr628018818407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1246391267763283987 : Extra.Classified 1246391267763283987 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 443, 80386408756097] ⟨pr5, pr7, pr443, pr80386408756097, trivial⟩ (by decide +kernel)⟩
theorem pr258067 : Nat.Prime 258067 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 3, 3, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr20393 : Nat.Prime 20393 := 
  lucas 3 [2, 2, 2, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr5640163 : Nat.Prime 5640163 := 
  lucas 2 [2, 3, 11, 97, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr97, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr230039688119 : Nat.Prime 230039688119 := 
  lucas 13 [2, 20393, 5640163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20393, pr5640163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1246678696069926457 : Extra.Classified 1246678696069926457 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 258067, 230039688119] ⟨pr3, pr7, pr258067, pr230039688119, trivial⟩ (by decide +kernel)⟩
theorem pr5297 : Nat.Prime 5297 := by norm_num
theorem pr31654873 : Nat.Prime 31654873 := 
  lucas 5 [2, 2, 2, 3, 3, 83, 5297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr83, pr5297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1125552121 : Nat.Prime 1125552121 := 
  lucas 17 [2, 2, 2, 3, 5, 7, 11, 181, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr11, pr181, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1247022330579747283 : Extra.Classified 1247022330579747283 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 31654873, 1125552121] ⟨pr5, pr7, pr31654873, pr1125552121, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr12377 : Nat.Prime 12377 := 
  lucas 6 [2, 2, 2, 7, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99017 : Nat.Prime 99017 := 
  lucas 3 [2, 2, 2, 12377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr12377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2243 : Nat.Prime 2243 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr10880510383 : Nat.Prime 10880510383 := 
  lucas 3 [2, 3, 3, 3, 7, 41, 313, 2243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr41, pr313, pr2243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2154710993187023 : Nat.Prime 2154710993187023 := 
  lucas 5 [2, 99017, 10880510383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr99017, pr10880510383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1247577665055286349 : Extra.Classified 1247577665055286349 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 193, 2154710993187023] ⟨pr3, pr193, pr2154710993187023, trivial⟩ (by decide +kernel)⟩
theorem pr10903 : Nat.Prime 10903 := 
  lucas 3 [2, 3, 23, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr84377 : Nat.Prime 84377 := 
  lucas 3 [2, 2, 2, 53, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr53, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3712589 : Nat.Prime 3712589 := 
  lucas 2 [2, 2, 11, 84377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr84377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr270551 : Nat.Prime 270551 := 
  lucas 7 [2, 5, 5, 7, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10280939 : Nat.Prime 10280939 := 
  lucas 2 [2, 19, 270551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr270551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1248466584152391403 : Extra.Classified 1248466584152391403 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 10903, 3712589, 10280939] ⟨pr3, pr10903, pr3712589, pr10280939, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr49277 : Nat.Prime 49277 := 
  lucas 2 [2, 2, 97, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47431 : Nat.Prime 47431 := 
  lucas 12 [2, 3, 3, 5, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr284587 : Nat.Prime 284587 := 
  lucas 2 [2, 3, 47431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1707523 : Nat.Prime 1707523 := 
  lucas 2 [2, 3, 284587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr284587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13820691163 : Nat.Prime 13820691163 := 
  lucas 3 [2, 3, 19, 71, 1707523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr71, pr1707523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1249712434135846181 : Extra.Classified 1249712434135846181 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 367, 49277, 13820691163] ⟨pr5, pr367, pr49277, pr13820691163, trivial⟩ (by decide +kernel)⟩
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr182657 : Nat.Prime 182657 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 1427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr1427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr290419 : Nat.Prime 290419 := 
  lucas 2 [2, 3, 97, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73564075948965911 : Nat.Prime 73564075948965911 := 
  lucas 11 [2, 5, 7, 11, 1801, 182657, 290419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr1801, pr182657, pr290419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1250589291132424583 : Extra.Classified 1250589291132424583 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 73564075948965911] ⟨pr17, pr73564075948965911, trivial⟩ (by decide +kernel)⟩
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr19531 : Nat.Prime 19531 := 
  lucas 13 [2, 3, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr27901 : Nat.Prime 27901 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67241411 : Nat.Prime 67241411 := 
  lucas 2 [2, 5, 241, 27901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr241, pr27901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1250612511040953841 : Extra.Classified 1250612511040953841 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 29, 4691, 19531, 67241411] ⟨pr7, pr29, pr4691, pr19531, pr67241411, trivial⟩ (by decide +kernel)⟩
theorem pr443119471 : Nat.Prime 443119471 := 
  lucas 3 [2, 3, 5, 167, 241, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr167, pr241, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr20165017 : Nat.Prime 20165017 := 
  lucas 5 [2, 2, 2, 3, 53, 83, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53, pr83, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr564620477 : Nat.Prime 564620477 := 
  lucas 2 [2, 2, 7, 20165017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr20165017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1250971635420039359 : Extra.Classified 1250971635420039359 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 443119471, 564620477] ⟨pr5, pr443119471, pr564620477, trivial⟩ (by decide +kernel)⟩
theorem pr609179 : Nat.Prime 609179 := 
  lucas 6 [2, 17, 19, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr820401713 : Nat.Prime 820401713 := 
  lucas 3 [2, 2, 2, 2, 13, 13, 127, 2389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr13, pr127, pr2389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1251927595284685699 : Extra.Classified 1251927595284685699 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 167, 609179, 820401713] ⟨pr3, pr5, pr167, pr609179, pr820401713, trivial⟩ (by decide +kernel)⟩
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr702127 : Nat.Prime 702127 := 
  lucas 3 [2, 3, 3, 19, 2053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr2053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6737 : Nat.Prime 6737 := by norm_num
theorem pr8301385297 : Nat.Prime 8301385297 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 43, 199, 6737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr43, pr199, pr6737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1253154752201746633 : Extra.Classified 1253154752201746633 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 43, 702127, 8301385297] ⟨pr5, pr43, pr702127, pr8301385297, trivial⟩ (by decide +kernel)⟩
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr4297 : Nat.Prime 4297 := by norm_num
theorem pr979717 : Nat.Prime 979717 := 
  lucas 2 [2, 2, 3, 19, 4297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr4297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8629 : Nat.Prime 8629 := by norm_num
theorem pr86291 : Nat.Prime 86291 := 
  lucas 2 [2, 5, 8629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr8629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6730699 : Nat.Prime 6730699 := 
  lucas 2 [2, 3, 13, 86291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr86291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1253784458446114709 : Extra.Classified 1253784458446114709 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 11, 3457, 979717, 6730699] ⟨pr5, pr11, pr3457, pr979717, pr6730699, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1240640061035853521, 1241455482978963221, 1241481998731886977, 1241628534833256173, 1242172393024224757, 1242402659330949659, 1242770065828203721, 1243626297614423237, 1244451468694609379, 1244784914650246979, 1245252326999106973, 1245698769917616149, 1246391267763283987, 1246678696069926457, 1247022330579747283, 1247577665055286349, 1248466584152391403, 1249712434135846181, 1250589291132424583, 1250612511040953841, 1250971635420039359, 1251927595284685699, 1253154752201746633, 1253784458446114709]
theorem checked : Safe Extra.Classified entries :=
  cons item1240640061035853521 (
  cons item1241455482978963221 (
  cons item1241481998731886977 (
  cons item1241628534833256173 (
  cons item1242172393024224757 (
  cons item1242402659330949659 (
  cons item1242770065828203721 (
  cons item1243626297614423237 (
  cons item1244451468694609379 (
  cons item1244784914650246979 (
  cons item1245252326999106973 (
  cons item1245698769917616149 (
  cons item1246391267763283987 (
  cons item1246678696069926457 (
  cons item1247022330579747283 (
  cons item1247577665055286349 (
  cons item1248466584152391403 (
  cons item1249712434135846181 (
  cons item1250589291132424583 (
  cons item1250612511040953841 (
  cons item1250971635420039359 (
  cons item1251927595284685699 (
  cons item1253154752201746633 (
  cons item1253784458446114709 (nil))))))))))))))))))))))))
end Sieve.Check15b70
