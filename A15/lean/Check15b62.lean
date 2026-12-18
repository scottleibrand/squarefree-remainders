import Extra
namespace Sieve.Check15b62
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr10253 : Nat.Prime 10253 := 
  lucas 2 [2, 2, 11, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4757393 : Nat.Prime 4757393 := 
  lucas 3 [2, 2, 2, 2, 29, 10253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr10253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr8586970672783 : Nat.Prime 8586970672783 := 
  lucas 5 [2, 3, 283, 1063, 4757393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr283, pr1063, pr4757393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1124214787451423207 : Extra.Classified 1124214787451423207 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 59, 317, 8586970672783] ⟨pr7, pr59, pr317, pr8586970672783, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4591 : Nat.Prime 4591 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr10880671 : Nat.Prime 10880671 := 
  lucas 6 [2, 3, 5, 79, 4591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr79, pr4591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr287141 : Nat.Prime 287141 := 
  lucas 2 [2, 2, 5, 7, 7, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8614231 : Nat.Prime 8614231 := 
  lucas 23 [2, 3, 5, 287141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr287141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3445692401 : Nat.Prime 3445692401 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 8614231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr8614231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6891384803 : Nat.Prime 6891384803 := 
  lucas 2 [2, 3445692401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3445692401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1124743361637642707 : Extra.Classified 1124743361637642707 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 10880671, 6891384803] ⟨pr3, pr5, pr10880671, pr6891384803, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr87103 : Nat.Prime 87103 := 
  lucas 3 [2, 3, 3, 3, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr16477 : Nat.Prime 16477 := 
  lucas 2 [2, 2, 3, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr164771 : Nat.Prime 164771 := 
  lucas 2 [2, 5, 16477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr16477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1124937364659257423 : Extra.Classified 1124937364659257423 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [113, 257, 2699, 87103, 164771] ⟨pr113, pr257, pr2699, pr87103, pr164771, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr59809 : Nat.Prime 59809 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr118922301713 : Nat.Prime 118922301713 := 
  lucas 3 [2, 2, 2, 2, 151, 823, 59809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr151, pr823, pr59809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr8725804965889663 : Nat.Prime 8725804965889663 := 
  lucas 3 [2, 3, 7, 1747, 118922301713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1747, pr118922301713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1125628840599770623 : Extra.Classified 1125628840599770623 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 43, 8725804965889663] ⟨pr3, pr43, pr8725804965889663, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr47581 : Nat.Prime 47581 := 
  lucas 2 [2, 2, 3, 5, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr1499257 : Nat.Prime 1499257 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 11, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104947991 : Nat.Prime 104947991 := 
  lucas 13 [2, 5, 7, 1499257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1499257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1126775145091263221 : Extra.Classified 1126775145091263221 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [47, 4801, 47581, 104947991] ⟨pr47, pr4801, pr47581, pr104947991, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr14627 : Nat.Prime 14627 := 
  lucas 2 [2, 71, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr120223 : Nat.Prime 120223 := 
  lucas 6 [2, 3, 3, 6679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr209401 : Nat.Prime 209401 := 
  lucas 17 [2, 2, 2, 3, 5, 5, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21358903 : Nat.Prime 21358903 := 
  lucas 5 [2, 3, 17, 209401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr209401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr128153419 : Nat.Prime 128153419 := 
  lucas 2 [2, 3, 21358903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr21358903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1126790103394379999 : Extra.Classified 1126790103394379999 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 14627, 120223, 128153419] ⟨pr5, pr14627, pr120223, pr128153419, trivial⟩ (by decide +kernel)⟩
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr82759 : Nat.Prime 82759 := 
  lucas 3 [2, 3, 13, 1061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3329 : Nat.Prime 3329 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr15107 : Nat.Prime 15107 := 
  lucas 2 [2, 7, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5419 : Nat.Prime 5419 := by norm_num
theorem pr2725280290571 : Nat.Prime 2725280290571 := 
  lucas 6 [2, 5, 3329, 5419, 15107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3329, pr5419, pr15107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1127707357836831041 : Extra.Classified 1127707357836831041 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 82759, 2725280290571] ⟨pr5, pr82759, pr2725280290571, trivial⟩ (by decide +kernel)⟩
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr664091 : Nat.Prime 664091 := 
  lucas 2 [2, 5, 7, 53, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr53, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr282809 : Nat.Prime 282809 := 
  lucas 3 [2, 2, 2, 23, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48077531 : Nat.Prime 48077531 := 
  lucas 6 [2, 5, 17, 282809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr282809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96155063 : Nat.Prime 96155063 := 
  lucas 5 [2, 48077531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr48077531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1127883440044492987 : Extra.Classified 1127883440044492987 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [17, 1039, 664091, 96155063] ⟨pr17, pr1039, pr664091, pr96155063, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr3739 : Nat.Prime 3739 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr20261 : Nat.Prime 20261 := 
  lucas 2 [2, 2, 5, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2796019 : Nat.Prime 2796019 := 
  lucas 3 [2, 3, 23, 20261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr20261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1128373143790029691 : Extra.Classified 1128373143790029691 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 1069, 3257, 3739, 2796019] ⟨pr31, pr1069, pr3257, pr3739, pr2796019, trivial⟩ (by decide +kernel)⟩
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr141161 : Nat.Prime 141161 := 
  lucas 3 [2, 2, 2, 5, 3529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr3529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40936691 : Nat.Prime 40936691 := 
  lucas 6 [2, 5, 29, 141161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr141161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122081318026819 : Nat.Prime 122081318026819 := 
  lucas 2 [2, 3, 307, 1619, 40936691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr307, pr1619, pr40936691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1128885947793999389 : Extra.Classified 1128885947793999389 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 1321, 122081318026819] ⟨pr7, pr1321, pr122081318026819, trivial⟩ (by decide +kernel)⟩
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr10723 : Nat.Prime 10723 := 
  lucas 2 [2, 3, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr3889 : Nat.Prime 3889 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr410833961 : Nat.Prime 410833961 := 
  lucas 3 [2, 2, 2, 5, 19, 139, 3889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr19, pr139, pr3889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376421464086711139 : Nat.Prime 376421464086711139 := 
  lucas 2 [2, 3, 3, 47, 101, 10723, 410833961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr101, pr10723, pr410833961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1129264392260133929 : Extra.Classified 1129264392260133929 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 376421464086711139] ⟨pr3, pr376421464086711139, trivial⟩ (by decide +kernel)⟩
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr2467 : Nat.Prime 2467 := by norm_num
theorem pr9532489 : Nat.Prime 9532489 := 
  lucas 11 [2, 2, 2, 3, 7, 23, 2467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr23, pr2467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr11402459 : Nat.Prime 11402459 := 
  lucas 2 [2, 59, 71, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr71, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22804919 : Nat.Prime 22804919 := 
  lucas 7 [2, 11402459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11402459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1130633113109146607 : Extra.Classified 1130633113109146607 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 743, 9532489, 22804919] ⟨pr7, pr743, pr9532489, pr22804919, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr9613 : Nat.Prime 9613 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr17509 : Nat.Prime 17509 := 
  lucas 2 [2, 2, 3, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4909908799 : Nat.Prime 4909908799 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 577, 17509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr577, pr17509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30584921728541977 : Nat.Prime 30584921728541977 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 9613, 4909908799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr9613, pr4909908799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1131642103956053153 : Extra.Classified 1131642103956053153 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [37, 30584921728541977] ⟨pr37, pr30584921728541977, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr108439 : Nat.Prime 108439 := 
  lucas 3 [2, 3, 11, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32314823 : Nat.Prime 32314823 := 
  lucas 5 [2, 149, 108439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr149, pr108439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr76965773 : Nat.Prime 76965773 := 
  lucas 2 [2, 2, 13, 37, 109, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr109, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1131646575856704637 : Extra.Classified 1131646575856704637 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 13, 32314823, 76965773] ⟨pr5, pr7, pr13, pr32314823, pr76965773, trivial⟩ (by decide +kernel)⟩
theorem pr5303 : Nat.Prime 5303 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr66103 : Nat.Prime 66103 := 
  lucas 3 [2, 3, 23, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr126223 : Nat.Prime 126223 := 
  lucas 6 [2, 3, 109, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr645756869 : Nat.Prime 645756869 := 
  lucas 2 [2, 2, 1279, 126223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1279, pr126223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1131831654249608617 : Extra.Classified 1131831654249608617 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 5303, 66103, 645756869] ⟨pr5, pr5303, pr66103, pr645756869, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr26293 : Nat.Prime 26293 := 
  lucas 6 [2, 2, 3, 7, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105173 : Nat.Prime 105173 := 
  lucas 2 [2, 2, 26293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr26293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr210347 : Nat.Prime 210347 := 
  lucas 2 [2, 105173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr105173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1262083 : Nat.Prime 1262083 := 
  lucas 2 [2, 3, 210347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr210347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4558643797 : Nat.Prime 4558643797 := 
  lucas 13 [2, 2, 3, 7, 43, 1262083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr43, pr1262083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1132950611904885121 : Extra.Classified 1132950611904885121 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [439, 491, 1153, 4558643797] ⟨pr439, pr491, pr1153, pr4558643797, trivial⟩ (by decide +kernel)⟩
theorem pr4127 : Nat.Prime 4127 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr68581 : Nat.Prime 68581 := 
  lucas 6 [2, 2, 3, 3, 3, 5, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr32029 : Nat.Prime 32029 := 
  lucas 2 [2, 2, 3, 17, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23829577 : Nat.Prime 23829577 := 
  lucas 5 [2, 2, 2, 3, 31, 32029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr32029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95318309 : Nat.Prime 95318309 := 
  lucas 2 [2, 2, 23829577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23829577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190636619 : Nat.Prime 190636619 := 
  lucas 2 [2, 95318309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr95318309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1133088688545369221 : Extra.Classified 1133088688545369221 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 4127, 68581, 190636619] ⟨pr3, pr7, pr4127, pr68581, pr190636619, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3203 : Nat.Prime 3203 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr14249 : Nat.Prime 14249 := 
  lucas 3 [2, 2, 2, 13, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr17977 : Nat.Prime 17977 := 
  lucas 5 [2, 2, 2, 3, 7, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1617358079723 : Nat.Prime 1617358079723 := 
  lucas 2 [2, 7, 11, 41, 14249, 17977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr41, pr14249, pr17977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1134507146528256923 : Extra.Classified 1134507146528256923 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 73, 3203, 1617358079723] ⟨pr3, pr73, pr3203, pr1617358079723, trivial⟩ (by decide +kernel)⟩
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr12377 : Nat.Prime 12377 := 
  lucas 6 [2, 2, 2, 7, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr135849953 : Nat.Prime 135849953 := 
  lucas 5 [2, 2, 2, 2, 2, 7, 7, 7, 12377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr7, pr12377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1623950338163 : Nat.Prime 1623950338163 := 
  lucas 2 [2, 43, 139, 135849953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr139, pr135849953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1137487894614586631 : Extra.Classified 1137487894614586631 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 31, 4519, 1623950338163] ⟨pr5, pr31, pr4519, pr1623950338163, trivial⟩ (by decide +kernel)⟩
theorem pr7873 : Nat.Prime 7873 := by norm_num
theorem pr1921013 : Nat.Prime 1921013 := 
  lucas 2 [2, 2, 61, 7873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr7873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142154963 : Nat.Prime 142154963 := 
  lucas 2 [2, 37, 1921013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr1921013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr2879 : Nat.Prime 2879 := by norm_num
theorem pr2667451081 : Nat.Prime 2667451081 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 1103, 2879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr1103, pr2879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1137574229171595041 : Extra.Classified 1137574229171595041 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 142154963, 2667451081] ⟨pr3, pr142154963, pr2667451081, trivial⟩ (by decide +kernel)⟩
theorem pr5683 : Nat.Prime 5683 := by norm_num
theorem pr8999 : Nat.Prime 8999 := by norm_num
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr62343107 : Nat.Prime 62343107 := 
  lucas 2 [2, 7, 1699, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1699, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1138226169433135099 : Extra.Classified 1138226169433135099 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 5683, 8999, 62343107] ⟨pr3, pr7, pr17, pr5683, pr8999, pr62343107, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr154991 : Nat.Prime 154991 := 
  lucas 11 [2, 5, 11, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13751111503 : Nat.Prime 13751111503 := 
  lucas 5 [2, 3, 3, 3, 31, 53, 154991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr53, pr154991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2703963561503909 : Nat.Prime 2703963561503909 := 
  lucas 2 [2, 2, 11, 41, 109, 13751111503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr41, pr109, pr13751111503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1138368659393145721 : Extra.Classified 1138368659393145721 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [421, 2703963561503909] ⟨pr421, pr2703963561503909, trivial⟩ (by decide +kernel)⟩
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr3584771 : Nat.Prime 3584771 := 
  lucas 2 [2, 5, 7, 83, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr83, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr45380790769 : Nat.Prime 45380790769 := 
  lucas 11 [2, 2, 2, 2, 3, 19, 197, 229, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr197, pr229, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1138758198940454341 : Extra.Classified 1138758198940454341 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 3584771, 45380790769] ⟨pr7, pr3584771, pr45380790769, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr201043441 : Nat.Prime 201043441 := 
  lucas 38 [2, 2, 2, 2, 3, 3, 5, 13, 47, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr13, pr47, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1206260647 : Nat.Prime 1206260647 := 
  lucas 3 [2, 3, 201043441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr201043441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118898699453497 : Nat.Prime 118898699453497 := 
  lucas 5 [2, 2, 2, 3, 3, 37, 37, 1206260647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr37, pr37, pr1206260647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1138930642065047771 : Extra.Classified 1138930642065047771 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 31, 103, 118898699453497] ⟨pr3, pr31, pr103, pr118898699453497, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1124214787451423207, 1124743361637642707, 1124937364659257423, 1125628840599770623, 1126775145091263221, 1126790103394379999, 1127707357836831041, 1127883440044492987, 1128373143790029691, 1128885947793999389, 1129264392260133929, 1130633113109146607, 1131642103956053153, 1131646575856704637, 1131831654249608617, 1132950611904885121, 1133088688545369221, 1134507146528256923, 1137487894614586631, 1137574229171595041, 1138226169433135099, 1138368659393145721, 1138758198940454341, 1138930642065047771]
theorem checked : Safe Extra.Classified entries :=
  cons item1124214787451423207 (
  cons item1124743361637642707 (
  cons item1124937364659257423 (
  cons item1125628840599770623 (
  cons item1126775145091263221 (
  cons item1126790103394379999 (
  cons item1127707357836831041 (
  cons item1127883440044492987 (
  cons item1128373143790029691 (
  cons item1128885947793999389 (
  cons item1129264392260133929 (
  cons item1130633113109146607 (
  cons item1131642103956053153 (
  cons item1131646575856704637 (
  cons item1131831654249608617 (
  cons item1132950611904885121 (
  cons item1133088688545369221 (
  cons item1134507146528256923 (
  cons item1137487894614586631 (
  cons item1137574229171595041 (
  cons item1138226169433135099 (
  cons item1138368659393145721 (
  cons item1138758198940454341 (
  cons item1138930642065047771 (nil))))))))))))))))))))))))
end Sieve.Check15b62
