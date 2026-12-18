import Extra
namespace Sieve.Check15b71
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr62233 : Nat.Prime 62233 := 
  lucas 7 [2, 2, 2, 3, 2593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr11807 : Nat.Prime 11807 := 
  lucas 5 [2, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr10862441 : Nat.Prime 10862441 := 
  lucas 3 [2, 2, 2, 5, 23, 11807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr11807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1352004581507 : Nat.Prime 1352004581507 := 
  lucas 2 [2, 62233, 10862441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr62233, pr10862441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40560137445211 : Nat.Prime 40560137445211 := 
  lucas 2 [2, 3, 5, 1352004581507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1352004581507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr243360824671267 : Nat.Prime 243360824671267 := 
  lucas 2 [2, 3, 40560137445211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr40560137445211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1254525051180382409 : Extra.Classified 1254525051180382409 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 1031, 243360824671267] ⟨pr5, pr1031, pr243360824671267, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr248971 : Nat.Prime 248971 := 
  lucas 7 [2, 3, 5, 43, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr43, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr33569 : Nat.Prime 33569 := 
  lucas 3 [2, 2, 2, 2, 2, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67139 : Nat.Prime 67139 := 
  lucas 2 [2, 33569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr33569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2148449 : Nat.Prime 2148449 := 
  lucas 3 [2, 2, 2, 2, 2, 67139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr67139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4296899 : Nat.Prime 4296899 := 
  lucas 2 [2, 2148449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2148449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8593799 : Nat.Prime 8593799 := 
  lucas 7 [2, 4296899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4296899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1254543429374469371 : Extra.Classified 1254543429374469371 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [709, 827, 248971, 8593799] ⟨pr709, pr827, pr248971, pr8593799, trivial⟩ (by decide +kernel)⟩
theorem pr4679 : Nat.Prime 4679 := by norm_num
theorem pr4967 : Nat.Prime 4967 := by norm_num
theorem pr8537 : Nat.Prime 8537 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr126493 : Nat.Prime 126493 := 
  lucas 5 [2, 2, 3, 83, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr83, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53637179705471 : Nat.Prime 53637179705471 := 
  lucas 13 [2, 5, 4967, 8537, 126493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4967, pr8537, pr126493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1254841819209494077 : Extra.Classified 1254841819209494077 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 4679, 53637179705471] ⟨pr5, pr4679, pr53637179705471, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr347239 : Nat.Prime 347239 := 
  lucas 7 [2, 3, 3, 101, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr101, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr449623113629 : Nat.Prime 449623113629 := 
  lucas 2 [2, 2, 13, 37, 673, 347239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr673, pr347239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134886934088701 : Nat.Prime 134886934088701 := 
  lucas 2 [2, 2, 3, 5, 5, 449623113629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr449623113629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1254853147827185435 : Extra.Classified 1254853147827185435 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 443, 134886934088701] ⟨pr3, pr7, pr443, pr134886934088701, trivial⟩ (by decide +kernel)⟩
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr655423811131 : Nat.Prime 655423811131 := 
  lucas 2 [2, 3, 5, 11, 509, 1097, 3557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr509, pr1097, pr3557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1255649795159980637 : Extra.Classified 1255649795159980637 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [971, 1973, 655423811131] ⟨pr971, pr1973, pr655423811131, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr27647 : Nat.Prime 27647 := 
  lucas 5 [2, 23, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr135491422309 : Nat.Prime 135491422309 := 
  lucas 2 [2, 2, 3, 11, 137, 271, 27647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr137, pr271, pr27647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr32423 : Nat.Prime 32423 := 
  lucas 5 [2, 13, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr114218998023642383 : Nat.Prime 114218998023642383 := 
  lucas 5 [2, 13, 32423, 135491422309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr32423, pr135491422309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1256408978260066229 : Extra.Classified 1256408978260066229 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 114218998023642383] ⟨pr11, pr114218998023642383, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr340919 : Nat.Prime 340919 := 
  lucas 13 [2, 17, 37, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr37, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr681839 : Nat.Prime 681839 := 
  lucas 7 [2, 340919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr340919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr115912631 : Nat.Prime 115912631 := 
  lucas 7 [2, 5, 17, 681839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr681839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4549 : Nat.Prime 4549 := by norm_num
theorem pr400313 : Nat.Prime 400313 := 
  lucas 3 [2, 2, 2, 11, 4549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr4549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549211311 : Nat.Prime 1549211311 := 
  lucas 6 [2, 3, 3, 5, 43, 400313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr43, pr400313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1257012113230785199 : Extra.Classified 1257012113230785199 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 115912631, 1549211311] ⟨pr7, pr115912631, pr1549211311, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr13681 : Nat.Prime 13681 := 
  lucas 22 [2, 2, 2, 2, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1579963967 : Nat.Prime 1579963967 := 
  lucas 10 [2, 7, 73, 113, 13681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr73, pr113, pr13681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4003628692379 : Nat.Prime 4003628692379 := 
  lucas 2 [2, 7, 181, 1579963967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr181, pr1579963967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32029029539033 : Nat.Prime 32029029539033 := 
  lucas 3 [2, 2, 2, 4003628692379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4003628692379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1258004193204599653 : Extra.Classified 1258004193204599653 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 31, 181, 32029029539033] ⟨pr7, pr31, pr181, pr32029029539033, trivial⟩ (by decide +kernel)⟩
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr23563 : Nat.Prime 23563 := 
  lucas 2 [2, 3, 3, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr35129 : Nat.Prime 35129 := 
  lucas 3 [2, 2, 2, 4391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3231869 : Nat.Prime 3231869 := 
  lucas 2 [2, 2, 23, 35129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr35129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122811023 : Nat.Prime 122811023 := 
  lucas 5 [2, 19, 3231869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr3231869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57875922698981 : Nat.Prime 57875922698981 := 
  lucas 2 [2, 2, 5, 23563, 122811023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23563, pr122811023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1258396187243943899 : Extra.Classified 1258396187243943899 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 1279, 57875922698981] ⟨pr17, pr1279, pr57875922698981, trivial⟩ (by decide +kernel)⟩
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr4423 : Nat.Prime 4423 := by norm_num
theorem pr26539 : Nat.Prime 26539 := 
  lucas 2 [2, 3, 4423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr514644289 : Nat.Prime 514644289 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 101, 26539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr101, pr26539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr62006402515877 : Nat.Prime 62006402515877 := 
  lucas 2 [2, 2, 7, 13, 331, 514644289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr331, pr514644289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1259164015889914271 : Extra.Classified 1259164015889914271 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 967, 62006402515877] ⟨pr3, pr7, pr967, pr62006402515877, trivial⟩ (by decide +kernel)⟩
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr85061 : Nat.Prime 85061 := 
  lucas 2 [2, 2, 5, 4253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr4253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3232319 : Nat.Prime 3232319 := 
  lucas 17 [2, 19, 85061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr85061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6464639 : Nat.Prime 6464639 := 
  lucas 11 [2, 3232319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3232319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21152298809 : Nat.Prime 21152298809 := 
  lucas 3 [2, 2, 2, 409, 6464639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr409, pr6464639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40781632103753 : Nat.Prime 40781632103753 := 
  lucas 3 [2, 2, 2, 241, 21152298809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr241, pr21152298809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1259785397317035971 : Extra.Classified 1259785397317035971 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 1471, 40781632103753] ⟨pr3, pr7, pr1471, pr40781632103753, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr25969 : Nat.Prime 25969 := 
  lucas 7 [2, 2, 2, 2, 3, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6427 : Nat.Prime 6427 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr64707037 : Nat.Prime 64707037 := 
  lucas 6 [2, 2, 3, 839, 6427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr839, pr6427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr258828149 : Nat.Prime 258828149 := 
  lucas 2 [2, 2, 64707037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr64707037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr517656299 : Nat.Prime 517656299 := 
  lucas 2 [2, 258828149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr258828149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349518427147007 : Nat.Prime 349518427147007 := 
  lucas 10 [2, 13, 25969, 517656299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr25969, pr517656299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1260013929864961259 : Extra.Classified 1260013929864961259 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 7, 103, 349518427147007] ⟨pr5, pr7, pr103, pr349518427147007, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr1495517 : Nat.Prime 1495517 := 
  lucas 2 [2, 2, 11, 41, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr41, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8973103 : Nat.Prime 8973103 := 
  lucas 3 [2, 3, 1495517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1495517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr35152333 : Nat.Prime 35152333 := 
  lucas 5 [2, 2, 3, 1559, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1559, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1260755742283102199 : Extra.Classified 1260755742283102199 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 571, 8973103, 35152333] ⟨pr7, pr571, pr8973103, pr35152333, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr56041 : Nat.Prime 56041 := 
  lucas 7 [2, 2, 2, 3, 5, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr87221 : Nat.Prime 87221 := 
  lucas 10 [2, 2, 5, 7, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174443 : Nat.Prime 174443 := 
  lucas 2 [2, 87221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr87221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1261554645617679557 : Extra.Classified 1261554645617679557 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 67, 197, 3259, 56041, 174443] ⟨pr3, pr67, pr197, pr3259, pr56041, pr174443, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr40443211 : Nat.Prime 40443211 := 
  lucas 17 [2, 3, 3, 5, 19, 67, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr67, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr12007 : Nat.Prime 12007 := 
  lucas 13 [2, 3, 3, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61091617 : Nat.Prime 61091617 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 53, 12007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr53, pr12007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1262548731054377621 : Extra.Classified 1262548731054377621 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 73, 40443211, 61091617] ⟨pr7, pr73, pr40443211, pr61091617, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr40693 : Nat.Prime 40693 := 
  lucas 2 [2, 2, 3, 3391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14405323 : Nat.Prime 14405323 := 
  lucas 2 [2, 3, 59, 40693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr40693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr864319381 : Nat.Prime 864319381 := 
  lucas 6 [2, 2, 3, 5, 14405323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr14405323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr560078958889 : Nat.Prime 560078958889 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 3, 864319381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr864319381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1263219446325977183 : Extra.Classified 1263219446325977183 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [101, 137, 163, 560078958889] ⟨pr101, pr137, pr163, pr560078958889, trivial⟩ (by decide +kernel)⟩
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr644363 : Nat.Prime 644363 := 
  lucas 2 [2, 199, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr57718183 : Nat.Prime 57718183 := 
  lucas 3 [2, 3, 971, 9907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr971, pr9907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1263951820859300077 : Extra.Classified 1263951820859300077 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 971, 644363, 57718183] ⟨pr5, pr7, pr971, pr644363, pr57718183, trivial⟩ (by decide +kernel)⟩
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr488815783 : Nat.Prime 488815783 := 
  lucas 5 [2, 3, 7, 13, 617, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr617, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr101834992072391 : Nat.Prime 101834992072391 := 
  lucas 13 [2, 5, 83, 251, 488815783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr83, pr251, pr488815783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1264485096562879559 : Extra.Classified 1264485096562879559 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 4139, 101834992072391] ⟨pr3, pr4139, pr101834992072391, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr355483 : Nat.Prime 355483 := 
  lucas 3 [2, 3, 3, 3, 29, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr29, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1215587 : Nat.Prime 1215587 := 
  lucas 2 [2, 263, 2311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr263, pr2311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5501 : Nat.Prime 5501 := by norm_num
theorem pr11003 : Nat.Prime 11003 := 
  lucas 2 [2, 5501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2926799 : Nat.Prime 2926799 := 
  lucas 7 [2, 7, 19, 11003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr11003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1264729886852749283 : Extra.Classified 1264729886852749283 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [355483, 1215587, 2926799] ⟨pr355483, pr1215587, pr2926799, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr33029 : Nat.Prime 33029 := 
  lucas 2 [2, 2, 23, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr594523 : Nat.Prime 594523 := 
  lucas 2 [2, 3, 3, 33029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr33029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr46749427 : Nat.Prime 46749427 := 
  lucas 7 [2, 3, 31, 37, 6793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr37, pr6793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr709936798423 : Nat.Prime 709936798423 := 
  lucas 3 [2, 3, 2531, 46749427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2531, pr46749427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1266221265626512199 : Extra.Classified 1266221265626512199 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 594523, 709936798423] ⟨pr3, pr594523, pr709936798423, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr424597 : Nat.Prime 424597 := 
  lucas 5 [2, 2, 3, 41, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2547583 : Nat.Prime 2547583 := 
  lucas 6 [2, 3, 424597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr424597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr33629 : Nat.Prime 33629 := 
  lucas 2 [2, 2, 7, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr130413263 : Nat.Prime 130413263 := 
  lucas 5 [2, 7, 277, 33629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr277, pr33629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1267490303991554231 : Extra.Classified 1267490303991554231 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 109, 2547583, 130413263] ⟨pr5, pr7, pr109, pr2547583, pr130413263, trivial⟩ (by decide +kernel)⟩
theorem pr31357 : Nat.Prime 31357 := 
  lucas 2 [2, 2, 3, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56379887 : Nat.Prime 56379887 := 
  lucas 5 [2, 29, 31, 31357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr31357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr10429 : Nat.Prime 10429 := 
  lucas 7 [2, 2, 3, 11, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307989229 : Nat.Prime 307989229 := 
  lucas 2 [2, 2, 3, 23, 107, 10429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr107, pr10429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1267601048761310491 : Extra.Classified 1267601048761310491 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [73, 56379887, 307989229] ⟨pr73, pr56379887, pr307989229, trivial⟩ (by decide +kernel)⟩
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr4931 : Nat.Prime 4931 := by norm_num
theorem pr483239 : Nat.Prime 483239 := 
  lucas 7 [2, 7, 7, 4931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr4931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3865913 : Nat.Prime 3865913 := 
  lucas 3 [2, 2, 2, 483239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr483239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46390957 : Nat.Prime 46390957 := 
  lucas 2 [2, 2, 3, 3865913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3865913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23844951899 : Nat.Prime 23844951899 := 
  lucas 2 [2, 257, 46390957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr257, pr46390957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64667509550089 : Nat.Prime 64667509550089 := 
  lucas 11 [2, 2, 2, 3, 113, 23844951899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr113, pr23844951899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1268841204882296273 : Extra.Classified 1268841204882296273 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 2803, 64667509550089] ⟨pr7, pr2803, pr64667509550089, trivial⟩ (by decide +kernel)⟩
theorem pr5417 : Nat.Prime 5417 := by norm_num
theorem pr198829 : Nat.Prime 198829 := 
  lucas 6 [2, 2, 3, 3, 3, 7, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4289 : Nat.Prime 4289 := by norm_num
theorem pr4889461 : Nat.Prime 4889461 := 
  lucas 6 [2, 2, 3, 5, 19, 4289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr4289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1269160633546208041 : Extra.Classified 1269160633546208041 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [241, 5417, 198829, 4889461] ⟨pr241, pr5417, pr198829, pr4889461, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1254525051180382409, 1254543429374469371, 1254841819209494077, 1254853147827185435, 1255649795159980637, 1256408978260066229, 1257012113230785199, 1258004193204599653, 1258396187243943899, 1259164015889914271, 1259785397317035971, 1260013929864961259, 1260755742283102199, 1261554645617679557, 1262548731054377621, 1263219446325977183, 1263951820859300077, 1264485096562879559, 1264729886852749283, 1266221265626512199, 1267490303991554231, 1267601048761310491, 1268841204882296273, 1269160633546208041]
theorem checked : Safe Extra.Classified entries :=
  cons item1254525051180382409 (
  cons item1254543429374469371 (
  cons item1254841819209494077 (
  cons item1254853147827185435 (
  cons item1255649795159980637 (
  cons item1256408978260066229 (
  cons item1257012113230785199 (
  cons item1258004193204599653 (
  cons item1258396187243943899 (
  cons item1259164015889914271 (
  cons item1259785397317035971 (
  cons item1260013929864961259 (
  cons item1260755742283102199 (
  cons item1261554645617679557 (
  cons item1262548731054377621 (
  cons item1263219446325977183 (
  cons item1263951820859300077 (
  cons item1264485096562879559 (
  cons item1264729886852749283 (
  cons item1266221265626512199 (
  cons item1267490303991554231 (
  cons item1267601048761310491 (
  cons item1268841204882296273 (
  cons item1269160633546208041 (nil))))))))))))))))))))))))
end Sieve.Check15b71
