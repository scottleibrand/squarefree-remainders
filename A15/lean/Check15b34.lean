import Extra
namespace Sieve.Check15b34
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr3257609 : Nat.Prime 3257609 := 
  lucas 6 [2, 2, 2, 17, 17, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr17, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr3253 : Nat.Prime 3253 := by norm_num
theorem pr73634909 : Nat.Prime 73634909 := 
  lucas 2 [2, 2, 3253, 5659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3253, pr5659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item716502868168199449 : Extra.Classified 716502868168199449 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [29, 103, 3257609, 73634909] ⟨pr29, pr103, pr3257609, pr73634909, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3527 : Nat.Prime 3527 := by norm_num
theorem pr21163 : Nat.Prime 21163 := 
  lucas 2 [2, 3, 3527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr113177 : Nat.Prime 113177 := 
  lucas 3 [2, 2, 2, 7, 43, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr43, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr55343 : Nat.Prime 55343 := 
  lucas 7 [2, 7, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99728087 : Nat.Prime 99728087 := 
  lucas 5 [2, 17, 53, 55343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr53, pr55343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item716595625919610623 : Extra.Classified 716595625919610623 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 21163, 113177, 99728087] ⟨pr3, pr21163, pr113177, pr99728087, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr48121 : Nat.Prime 48121 := 
  lucas 13 [2, 2, 2, 3, 5, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29501 : Nat.Prime 29501 := 
  lucas 2 [2, 2, 5, 5, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55637653802233 : Nat.Prime 55637653802233 := 
  lucas 10 [2, 2, 2, 3, 23, 71, 29501, 48121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr71, pr29501, pr48121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item716779893934184123 : Extra.Classified 716779893934184123 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 991, 55637653802233] ⟨pr13, pr991, pr55637653802233, trivial⟩ (by decide +kernel)⟩
theorem pr8329 : Nat.Prime 8329 := by norm_num
theorem pr197371 : Nat.Prime 197371 := 
  lucas 2 [2, 3, 3, 3, 5, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr1627916009 : Nat.Prime 1627916009 := 
  lucas 3 [2, 2, 2, 1031, 197371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1031, pr197371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr86181873516461 : Nat.Prime 86181873516461 := 
  lucas 2 [2, 2, 5, 2647, 1627916009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2647, pr1627916009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item717808824518605717 : Extra.Classified 717808824518605717 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [8329, 86181873516461] ⟨pr8329, pr86181873516461, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr5879 : Nat.Prime 5879 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr631597 : Nat.Prime 631597 := 
  lucas 2 [2, 2, 3, 7, 73, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr73, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr135161759 : Nat.Prime 135161759 := 
  lucas 13 [2, 107, 631597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr631597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr270323519 : Nat.Prime 270323519 := 
  lucas 7 [2, 135161759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr135161759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item717864026196233729 : Extra.Classified 717864026196233729 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 61, 1481, 5879, 270323519] ⟨pr5, pr61, pr1481, pr5879, pr270323519, trivial⟩ (by decide +kernel)⟩
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr812501 : Nat.Prime 812501 := 
  lucas 2 [2, 2, 5, 5, 5, 5, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8807 : Nat.Prime 8807 := by norm_num
theorem pr70457 : Nat.Prime 70457 := 
  lucas 3 [2, 2, 2, 8807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr8807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125942042505401 : Nat.Prime 125942042505401 := 
  lucas 3 [2, 2, 2, 5, 5, 11, 70457, 812501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr11, pr70457, pr812501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item718247468408305999 : Extra.Classified 718247468408305999 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 1901, 125942042505401] ⟨pr3, pr1901, pr125942042505401, trivial⟩ (by decide +kernel)⟩
theorem pr9377 : Nat.Prime 9377 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr311299 : Nat.Prime 311299 := 
  lucas 7 [2, 3, 13, 13, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1895188313 : Nat.Prime 1895188313 := 
  lucas 3 [2, 2, 2, 761, 311299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr761, pr311299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143697768037754087 : Nat.Prime 143697768037754087 := 
  lucas 5 [2, 13, 311, 9377, 1895188313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr311, pr9377, pr1895188313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item718488840188770499 : Extra.Classified 718488840188770499 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 143697768037754087] ⟨pr5, pr143697768037754087, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr32969 : Nat.Prime 32969 := 
  lucas 3 [2, 2, 2, 13, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr145423 : Nat.Prime 145423 := 
  lucas 3 [2, 3, 3, 3, 2693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr315567911 : Nat.Prime 315567911 := 
  lucas 28 [2, 5, 7, 31, 145423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr31, pr145423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162833042077 : Nat.Prime 162833042077 := 
  lucas 5 [2, 2, 3, 43, 315567911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr315567911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10736885128473227 : Nat.Prime 10736885128473227 := 
  lucas 2 [2, 32969, 162833042077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32969, pr162833042077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item719371303607706241 : Extra.Classified 719371303607706241 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [67, 10736885128473227] ⟨pr67, pr10736885128473227, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr10091 : Nat.Prime 10091 := 
  lucas 2 [2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr1212703 : Nat.Prime 1212703 := 
  lucas 3 [2, 3, 359, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr359, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1212703001 : Nat.Prime 1212703001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 1212703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr1212703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2425406003 : Nat.Prime 2425406003 := 
  lucas 2 [2, 1212703001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1212703001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr538444983478007 : Nat.Prime 538444983478007 := 
  lucas 5 [2, 11, 10091, 2425406003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr10091, pr2425406003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item719900942910095423 : Extra.Classified 719900942910095423 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 191, 538444983478007] ⟨pr7, pr191, pr538444983478007, trivial⟩ (by decide +kernel)⟩
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr15473 : Nat.Prime 15473 := 
  lucas 3 [2, 2, 2, 2, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3169 : Nat.Prime 3169 := by norm_num
theorem pr392957 : Nat.Prime 392957 := 
  lucas 2 [2, 2, 31, 3169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr3169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97283578577 : Nat.Prime 97283578577 := 
  lucas 3 [2, 2, 2, 2, 15473, 392957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr15473, pr392957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1765696951172551 : Nat.Prime 1765696951172551 := 
  lucas 3 [2, 3, 5, 5, 11, 11, 97283578577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr11, pr97283578577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240134785359466937 : Nat.Prime 240134785359466937 := 
  lucas 3 [2, 2, 2, 17, 1765696951172551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr1765696951172551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item720404356078400827 : Extra.Classified 720404356078400827 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 240134785359466937] ⟨pr3, pr240134785359466937, trivial⟩ (by decide +kernel)⟩
theorem pr5881 : Nat.Prime 5881 := by norm_num
theorem pr5347 : Nat.Prime 5347 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr33023 : Nat.Prime 33023 := 
  lucas 5 [2, 11, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66047 : Nat.Prime 66047 := 
  lucas 5 [2, 33023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr33023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr924659 : Nat.Prime 924659 := 
  lucas 2 [2, 7, 66047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr66047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1849319 : Nat.Prime 1849319 := 
  lucas 19 [2, 924659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr924659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19776617387 : Nat.Prime 19776617387 := 
  lucas 2 [2, 5347, 1849319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5347, pr1849319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item721680509922544327 : Extra.Classified 721680509922544327 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 17, 73, 5881, 19776617387] ⟨pr5, pr17, pr73, pr5881, pr19776617387, trivial⟩ (by decide +kernel)⟩
theorem pr1303 : Nat.Prime 1303 := by norm_num
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr26391376406251 : Nat.Prime 26391376406251 := 
  lucas 10 [2, 3, 3, 5, 5, 5, 5, 5, 5, 5, 17, 401, 2753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr5, pr5, pr5, pr5, pr17, pr401, pr2753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item722147232604246121 : Extra.Classified 722147232604246121 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 1303, 26391376406251] ⟨pr3, pr7, pr1303, pr26391376406251, trivial⟩ (by decide +kernel)⟩
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr64451 : Nat.Prime 64451 := 
  lucas 2 [2, 5, 5, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11730083 : Nat.Prime 11730083 := 
  lucas 2 [2, 7, 13, 64451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr64451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr1057993 : Nat.Prime 1057993 := 
  lucas 5 [2, 2, 2, 3, 13, 3391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr3391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44435707 : Nat.Prime 44435707 := 
  lucas 2 [2, 3, 7, 1057993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1057993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2932756663 : Nat.Prime 2932756663 := 
  lucas 3 [2, 3, 11, 44435707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr44435707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item722431060591653641 : Extra.Classified 722431060591653641 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 11730083, 2932756663] ⟨pr3, pr7, pr11730083, pr2932756663, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr1074109 : Nat.Prime 1074109 := 
  lucas 10 [2, 2, 3, 7, 19, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr19, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr95507 : Nat.Prime 95507 := 
  lucas 2 [2, 17, 53, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr53, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2964537281 : Nat.Prime 2964537281 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 97, 95507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr97, pr95507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item722821611579181787 : Extra.Classified 722821611579181787 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [227, 1074109, 2964537281] ⟨pr227, pr1074109, pr2964537281, trivial⟩ (by decide +kernel)⟩
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr17789 : Nat.Prime 17789 := 
  lucas 2 [2, 2, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr474041273 : Nat.Prime 474041273 := 
  lucas 3 [2, 2, 2, 3331, 17789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3331, pr17789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5861 : Nat.Prime 5861 := by norm_num
theorem pr44871817 : Nat.Prime 44871817 := 
  lucas 5 [2, 2, 2, 3, 11, 29, 5861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr29, pr5861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1525641779 : Nat.Prime 1525641779 := 
  lucas 2 [2, 17, 44871817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr44871817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item723217171059144731 : Extra.Classified 723217171059144731 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [474041273, 1525641779] ⟨pr474041273, pr1525641779, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr281747 : Nat.Prime 281747 := 
  lucas 2 [2, 179, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929765101 : Nat.Prime 929765101 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 281747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr281747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item723780329819332333 : Extra.Classified 723780329819332333 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 13, 17, 607, 829, 929765101] ⟨pr7, pr13, pr17, pr607, pr829, pr929765101, trivial⟩ (by decide +kernel)⟩
theorem pr6481 : Nat.Prime 6481 := by norm_num
theorem pr3538627 : Nat.Prime 3538627 := 
  lucas 7 [2, 3, 7, 13, 6481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr6481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr22283 : Nat.Prime 22283 := 
  lucas 2 [2, 13, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5981 : Nat.Prime 5981 := by norm_num
theorem pr2829655076175727 : Nat.Prime 2829655076175727 := 
  lucas 5 [2, 3, 5981, 22283, 3538627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5981, pr22283, pr3538627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr724391699500986113 : Nat.Prime 724391699500986113 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2829655076175727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2829655076175727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item724391699500986241 : Extra.Classified 724391699500986241 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [724391699500986113] ⟨pr724391699500986113, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr8093 : Nat.Prime 8093 := by norm_num
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr286547 : Nat.Prime 286547 := 
  lucas 2 [2, 13, 103, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr103, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item725850097873735837 : Extra.Classified 725850097873735837 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 31, 163, 8093, 8849, 286547] ⟨pr7, pr31, pr163, pr8093, pr8849, pr286547, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr2927 : Nat.Prime 2927 := by norm_num
theorem pr14471089 : Nat.Prime 14471089 := 
  lucas 7 [2, 2, 2, 2, 3, 103, 2927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr103, pr2927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item726207627255267991 : Extra.Classified 726207627255267991 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 41, 619, 797, 827, 14471089] ⟨pr3, pr41, pr619, pr797, pr827, pr14471089, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr31249 : Nat.Prime 31249 := 
  lucas 23 [2, 2, 2, 2, 3, 3, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr34739 : Nat.Prime 34739 := 
  lucas 6 [2, 11, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20759 : Nat.Prime 20759 := 
  lucas 7 [2, 97, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr664289 : Nat.Prime 664289 := 
  lucas 3 [2, 2, 2, 2, 2, 20759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr20759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item729057283866619481 : Extra.Classified 729057283866619481 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 337, 31249, 34739, 664289] ⟨pr3, pr337, pr31249, pr34739, pr664289, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr29129 : Nat.Prime 29129 := 
  lucas 3 [2, 2, 2, 11, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2938591 : Nat.Prime 2938591 := 
  lucas 15 [2, 3, 3, 5, 103, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr103, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item729202053649796491 : Extra.Classified 729202053649796491 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 139, 659, 29129, 2938591] ⟨pr3, pr31, pr139, pr659, pr29129, pr2938591, trivial⟩ (by decide +kernel)⟩
theorem pr8467 : Nat.Prime 8467 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr10159 : Nat.Prime 10159 := 
  lucas 3 [2, 3, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr15541 : Nat.Prime 15541 := 
  lucas 6 [2, 2, 3, 5, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90971 : Nat.Prime 90971 := 
  lucas 2 [2, 5, 11, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr545827 : Nat.Prime 545827 := 
  lucas 3 [2, 3, 90971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr90971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item729649846282955987 : Extra.Classified 729649846282955987 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [8467, 10159, 15541, 545827] ⟨pr8467, pr10159, pr15541, pr545827, trivial⟩ (by decide +kernel)⟩
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr171937 : Nat.Prime 171937 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr687749 : Nat.Prime 687749 := 
  lucas 2 [2, 2, 171937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr171937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr1020401 : Nat.Prime 1020401 := 
  lucas 6 [2, 2, 2, 2, 5, 5, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr459180451 : Nat.Prime 459180451 := 
  lucas 2 [2, 3, 3, 5, 5, 1020401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr1020401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item729815870643982537 : Extra.Classified 729815870643982537 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2311, 687749, 459180451] ⟨pr2311, pr687749, pr459180451, trivial⟩ (by decide +kernel)⟩
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr597673 : Nat.Prime 597673 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr62549 : Nat.Prime 62549 := 
  lucas 2 [2, 2, 19, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57795277 : Nat.Prime 57795277 := 
  lucas 13 [2, 2, 3, 7, 11, 62549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr62549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item729852213679007357 : Extra.Classified 729852213679007357 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7043, 597673, 57795277] ⟨pr3, pr7043, pr597673, pr57795277, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [716502868168199449, 716595625919610623, 716779893934184123, 717808824518605717, 717864026196233729, 718247468408305999, 718488840188770499, 719371303607706241, 719900942910095423, 720404356078400827, 721680509922544327, 722147232604246121, 722431060591653641, 722821611579181787, 723217171059144731, 723780329819332333, 724391699500986241, 725850097873735837, 726207627255267991, 729057283866619481, 729202053649796491, 729649846282955987, 729815870643982537, 729852213679007357]
theorem checked : Safe Extra.Classified entries :=
  cons item716502868168199449 (
  cons item716595625919610623 (
  cons item716779893934184123 (
  cons item717808824518605717 (
  cons item717864026196233729 (
  cons item718247468408305999 (
  cons item718488840188770499 (
  cons item719371303607706241 (
  cons item719900942910095423 (
  cons item720404356078400827 (
  cons item721680509922544327 (
  cons item722147232604246121 (
  cons item722431060591653641 (
  cons item722821611579181787 (
  cons item723217171059144731 (
  cons item723780329819332333 (
  cons item724391699500986241 (
  cons item725850097873735837 (
  cons item726207627255267991 (
  cons item729057283866619481 (
  cons item729202053649796491 (
  cons item729649846282955987 (
  cons item729815870643982537 (
  cons item729852213679007357 (nil))))))))))))))))))))))))
end Sieve.Check15b34
