import Extra
namespace Sieve.Check15b67
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr23197 : Nat.Prime 23197 := 
  lucas 2 [2, 2, 3, 1933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr82010859377 : Nat.Prime 82010859377 := 
  lucas 3 [2, 2, 2, 2, 79, 2797, 23197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr79, pr2797, pr23197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34191147382865071 : Nat.Prime 34191147382865071 := 
  lucas 3 [2, 3, 5, 13, 1069, 82010859377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr1069, pr82010859377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1196690158400277487 : Extra.Classified 1196690158400277487 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 34191147382865071] ⟨pr5, pr7, pr34191147382865071, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr209393 : Nat.Prime 209393 := 
  lucas 3 [2, 2, 2, 2, 23, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr418787 : Nat.Prime 418787 := 
  lucas 2 [2, 209393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr209393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4842408116207 : Nat.Prime 4842408116207 := 
  lucas 5 [2, 29, 31, 59, 109, 418787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr59, pr109, pr418787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1196864117226074837 : Extra.Classified 1196864117226074837 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 17, 31, 67, 4842408116207] ⟨pr7, pr17, pr31, pr67, pr4842408116207, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1634837 : Nat.Prime 1634837 := 
  lucas 2 [2, 2, 7, 7, 19, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr4153 : Nat.Prime 4153 := by norm_num
theorem pr24919 : Nat.Prime 24919 := 
  lucas 3 [2, 3, 4153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52579091 : Nat.Prime 52579091 := 
  lucas 2 [2, 5, 211, 24919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr211, pr24919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr315474547 : Nat.Prime 315474547 := 
  lucas 2 [2, 3, 52579091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr52579091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr52368774803 : Nat.Prime 52368774803 := 
  lucas 2 [2, 83, 315474547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr315474547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104737549607 : Nat.Prime 104737549607 := 
  lucas 5 [2, 52368774803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr52368774803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1198601749708017509 : Extra.Classified 1198601749708017509 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 1634837, 104737549607] ⟨pr7, pr1634837, pr104737549607, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr26183 : Nat.Prime 26183 := 
  lucas 5 [2, 13, 19, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr624396923762111 : Nat.Prime 624396923762111 := 
  lucas 11 [2, 5, 29, 113, 263, 2767, 26183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr113, pr263, pr2767, pr26183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1199466490547015359 : Extra.Classified 1199466490547015359 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [17, 113, 624396923762111] ⟨pr17, pr113, pr624396923762111, trivial⟩ (by decide +kernel)⟩
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr38711 : Nat.Prime 38711 := 
  lucas 7 [2, 5, 7, 7, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21678161 : Nat.Prime 21678161 := 
  lucas 6 [2, 2, 2, 2, 5, 7, 38711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr38711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr2380825709987 : Nat.Prime 2380825709987 := 
  lucas 2 [2, 89, 617, 21678161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr617, pr21678161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr585683124656803 : Nat.Prime 585683124656803 := 
  lucas 3 [2, 3, 41, 2380825709987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr2380825709987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1200064722421789603 : Extra.Classified 1200064722421789603 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 683, 585683124656803] ⟨pr3, pr683, pr585683124656803, trivial⟩ (by decide +kernel)⟩
theorem pr4663 : Nat.Prime 4663 := by norm_num
theorem pr587539 : Nat.Prime 587539 := 
  lucas 10 [2, 3, 3, 7, 4663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr4663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr53327 : Nat.Prime 53327 := 
  lucas 5 [2, 7, 13, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276767131 : Nat.Prime 276767131 := 
  lucas 7 [2, 3, 5, 173, 53327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr173, pr53327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1200885804765805657 : Extra.Classified 1200885804765805657 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 211, 587539, 276767131] ⟨pr5, pr7, pr211, pr587539, pr276767131, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr519373 : Nat.Prime 519373 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28046143 : Nat.Prime 28046143 := 
  lucas 5 [2, 3, 3, 3, 519373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr519373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112184573 : Nat.Prime 112184573 := 
  lucas 2 [2, 2, 28046143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr28046143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80099785123 : Nat.Prime 80099785123 := 
  lucas 2 [2, 3, 7, 17, 112184573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr112184573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr222997801782433 : Nat.Prime 222997801782433 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 29, 80099785123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr80099785123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr1201066160400184139 : Nat.Prime 1201066160400184139 := 
  lucas 2 [2, 2693, 222997801782433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2693, pr222997801782433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1201066160400184171 : Extra.Classified 1201066160400184171 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1201066160400184139] ⟨pr1201066160400184139, trivial⟩ (by decide +kernel)⟩
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr19826423 : Nat.Prime 19826423 := 
  lucas 7 [2, 7, 11, 31, 4153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr31, pr4153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr1212600526263937 : Nat.Prime 1212600526263937 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 17, 347, 19826423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr17, pr347, pr19826423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1201687121527561631 : Extra.Classified 1201687121527561631 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [991, 1212600526263937] ⟨pr991, pr1212600526263937, trivial⟩ (by decide +kernel)⟩
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr1124593 : Nat.Prime 1124593 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 3347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr3347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr438661 : Nat.Prime 438661 := 
  lucas 17 [2, 2, 3, 3, 5, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111489210333899 : Nat.Prime 111489210333899 := 
  lucas 2 [2, 113, 438661, 1124593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr438661, pr1124593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1202188155030432949 : Extra.Classified 1202188155030432949 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [41, 263, 111489210333899] ⟨pr41, pr263, pr111489210333899, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr442171 : Nat.Prime 442171 := 
  lucas 2 [2, 3, 3, 5, 17, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr432443239 : Nat.Prime 432443239 := 
  lucas 3 [2, 3, 163, 442171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr163, pr442171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2816935258847 : Nat.Prime 2816935258847 := 
  lucas 5 [2, 3257, 432443239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3257, pr432443239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1202203178964946183 : Extra.Classified 1202203178964946183 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 13, 31, 353, 2816935258847] ⟨pr3, pr13, pr31, pr353, pr2816935258847, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr3381743 : Nat.Prime 3381743 := 
  lucas 5 [2, 7, 13, 17, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr17, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr89917 : Nat.Prime 89917 := 
  lucas 2 [2, 2, 3, 59, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr539503 : Nat.Prime 539503 := 
  lucas 5 [2, 3, 89917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733433118479059 : Nat.Prime 733433118479059 := 
  lucas 3 [2, 3, 67, 539503, 3381743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr539503, pr3381743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1203563747424136331 : Extra.Classified 1203563747424136331 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 547, 733433118479059] ⟨pr3, pr547, pr733433118479059, trivial⟩ (by decide +kernel)⟩
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr116257 : Nat.Prime 116257 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 7, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr139487 : Nat.Prime 139487 := 
  lucas 5 [2, 97, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145624429 : Nat.Prime 145624429 := 
  lucas 2 [2, 2, 3, 3, 29, 139487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr139487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr582497717 : Nat.Prime 582497717 := 
  lucas 2 [2, 2, 145624429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr145624429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1204390188561509167 : Extra.Classified 1204390188561509167 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 3557, 116257, 582497717] ⟨pr5, pr3557, pr116257, pr582497717, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr2758121 : Nat.Prime 2758121 := 
  lucas 6 [2, 2, 2, 5, 53, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr53, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr109491058113080269 : Nat.Prime 109491058113080269 := 
  lucas 2 [2, 2, 3, 197, 3557, 4721, 2758121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr197, pr3557, pr4721, pr2758121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1204401639243882991 : Extra.Classified 1204401639243882991 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [11, 109491058113080269] ⟨pr11, pr109491058113080269, trivial⟩ (by decide +kernel)⟩
theorem pr35317 : Nat.Prime 35317 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr9749 : Nat.Prime 9749 := by norm_num
theorem pr116989 : Nat.Prime 116989 := 
  lucas 10 [2, 2, 3, 9749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383560603357 : Nat.Prime 383560603357 := 
  lucas 19 [2, 2, 3, 7, 23, 1697, 116989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr23, pr1697, pr116989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1205612674759566049 : Extra.Classified 1205612674759566049 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [89, 35317, 383560603357] ⟨pr89, pr35317, pr383560603357, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1872109 : Nat.Prime 1872109 := 
  lucas 6 [2, 2, 3, 3, 7, 17, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr17, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643065697283 : Nat.Prime 643065697283 := 
  lucas 2 [2, 41, 59, 71, 1872109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr59, pr71, pr1872109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1206731429856774803 : Extra.Classified 1206731429856774803 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [37, 41, 1237, 643065697283] ⟨pr37, pr41, pr1237, pr643065697283, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr3343 : Nat.Prime 3343 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr21997 : Nat.Prime 21997 := 
  lucas 7 [2, 2, 3, 3, 13, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr385301211761 : Nat.Prime 385301211761 := 
  lucas 3 [2, 2, 2, 2, 5, 373, 587, 21997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr373, pr587, pr21997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1206914048009250583 : Extra.Classified 1206914048009250583 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [937, 3343, 385301211761] ⟨pr937, pr3343, pr385301211761, trivial⟩ (by decide +kernel)⟩
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr41687 : Nat.Prime 41687 := 
  lucas 5 [2, 19, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2711 : Nat.Prime 2711 := by norm_num
theorem pr37346737 : Nat.Prime 37346737 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 41, 2711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr41, pr2711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1206983248586233267 : Extra.Classified 1206983248586233267 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [23, 37, 911, 41687, 37346737] ⟨pr23, pr37, pr911, pr41687, pr37346737, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr5233 : Nat.Prime 5233 := by norm_num
theorem pr23994025018937 : Nat.Prime 23994025018937 := 
  lucas 3 [2, 2, 2, 7, 17, 17, 73, 3881, 5233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr17, pr17, pr73, pr3881, pr5233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80475959913514699 : Nat.Prime 80475959913514699 := 
  lucas 3 [2, 3, 13, 43, 23994025018937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr43, pr23994025018937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1207139398702722533 : Extra.Classified 1207139398702722533 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 80475959913514699] ⟨pr3, pr5, pr80475959913514699, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr114441133 : Nat.Prime 114441133 := 
  lucas 6 [2, 2, 3, 13, 271, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr271, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr38223338423 : Nat.Prime 38223338423 := 
  lucas 5 [2, 167, 114441133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr114441133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76446676847 : Nat.Prime 76446676847 := 
  lucas 5 [2, 38223338423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr38223338423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1528933536941 : Nat.Prime 1528933536941 := 
  lucas 3 [2, 2, 5, 76446676847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr76446676847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1209048533408667071 : Extra.Classified 1209048533408667071 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 11, 31, 773, 1528933536941] ⟨pr3, pr11, pr31, pr773, pr1528933536941, trivial⟩ (by decide +kernel)⟩
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr241823 : Nat.Prime 241823 := 
  lucas 5 [2, 7, 23, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1576363 : Nat.Prime 1576363 := 
  lucas 2 [2, 3, 59, 61, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr61, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1377741263 : Nat.Prime 1377741263 := 
  lucas 5 [2, 19, 23, 1576363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr23, pr1576363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1210404885932417249 : Extra.Classified 1210404885932417249 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 173, 241823, 1377741263] ⟨pr3, pr7, pr173, pr241823, pr1377741263, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr12809 : Nat.Prime 12809 := 
  lucas 3 [2, 2, 2, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr5401548741793 : Nat.Prime 5401548741793 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 7, 7, 157, 571, 12809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr7, pr157, pr571, pr12809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13017732467721131 : Nat.Prime 13017732467721131 := 
  lucas 2 [2, 5, 241, 5401548741793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr241, pr5401548741793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1210649119498065199 : Extra.Classified 1210649119498065199 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 13017732467721131] ⟨pr3, pr31, pr13017732467721131, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr41887 : Nat.Prime 41887 := 
  lucas 3 [2, 3, 3, 13, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251323 : Nat.Prime 251323 := 
  lucas 3 [2, 3, 41887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36190513 : Nat.Prime 36190513 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 251323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr251323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr144762053 : Nat.Prime 144762053 := 
  lucas 2 [2, 2, 36190513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr36190513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr312241 : Nat.Prime 312241 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174230479 : Nat.Prime 174230479 := 
  lucas 3 [2, 3, 3, 31, 312241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr312241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8363062993 : Nat.Prime 8363062993 := 
  lucas 5 [2, 2, 2, 2, 3, 174230479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr174230479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1210654168235005141 : Extra.Classified 1210654168235005141 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [144762053, 8363062993] ⟨pr144762053, pr8363062993, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr46150129 : Nat.Prime 46150129 := 
  lucas 31 [2, 2, 2, 2, 3, 3, 3, 317, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr317, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7253 : Nat.Prime 7253 := by norm_num
theorem pr337404700722097 : Nat.Prime 337404700722097 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 7, 7253, 46150129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr7253, pr46150129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1210945470891606389 : Extra.Classified 1210945470891606389 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [37, 97, 337404700722097] ⟨pr37, pr97, pr337404700722097, trivial⟩ (by decide +kernel)⟩
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr176317 : Nat.Prime 176317 := 
  lucas 2 [2, 2, 3, 7, 2099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr2099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7027 : Nat.Prime 7027 := by norm_num
theorem pr10271 : Nat.Prime 10271 := 
  lucas 7 [2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20543 : Nat.Prime 20543 := 
  lucas 5 [2, 10271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6868442350381 : Nat.Prime 6868442350381 := 
  lucas 7 [2, 2, 3, 5, 13, 61, 7027, 20543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr61, pr7027, pr20543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1211023149892126841 : Extra.Classified 1211023149892126841 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [176317, 6868442350381] ⟨pr176317, pr6868442350381, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1196690158400277487, 1196864117226074837, 1198601749708017509, 1199466490547015359, 1200064722421789603, 1200885804765805657, 1201066160400184171, 1201687121527561631, 1202188155030432949, 1202203178964946183, 1203563747424136331, 1204390188561509167, 1204401639243882991, 1205612674759566049, 1206731429856774803, 1206914048009250583, 1206983248586233267, 1207139398702722533, 1209048533408667071, 1210404885932417249, 1210649119498065199, 1210654168235005141, 1210945470891606389, 1211023149892126841]
theorem checked : Safe Extra.Classified entries :=
  cons item1196690158400277487 (
  cons item1196864117226074837 (
  cons item1198601749708017509 (
  cons item1199466490547015359 (
  cons item1200064722421789603 (
  cons item1200885804765805657 (
  cons item1201066160400184171 (
  cons item1201687121527561631 (
  cons item1202188155030432949 (
  cons item1202203178964946183 (
  cons item1203563747424136331 (
  cons item1204390188561509167 (
  cons item1204401639243882991 (
  cons item1205612674759566049 (
  cons item1206731429856774803 (
  cons item1206914048009250583 (
  cons item1206983248586233267 (
  cons item1207139398702722533 (
  cons item1209048533408667071 (
  cons item1210404885932417249 (
  cons item1210649119498065199 (
  cons item1210654168235005141 (
  cons item1210945470891606389 (
  cons item1211023149892126841 (nil))))))))))))))))))))))))
end Sieve.Check15b67
