import Extra
namespace Sieve.Check15b59
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr64567 : Nat.Prime 64567 := 
  lucas 3 [2, 3, 3, 17, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr20921 : Nat.Prime 20921 := 
  lucas 3 [2, 2, 2, 5, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41843 : Nat.Prime 41843 := 
  lucas 2 [2, 20921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr836861 : Nat.Prime 836861 := 
  lucas 2 [2, 2, 5, 41843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079281312801830839 : Extra.Classified 1079281312801830839 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 31, 397, 541, 64567, 836861] ⟨pr3, pr31, pr397, pr541, pr64567, pr836861, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7477 : Nat.Prime 7477 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr36191 : Nat.Prime 36191 := 
  lucas 7 [2, 5, 7, 11, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr27541 : Nat.Prime 27541 := 
  lucas 19 [2, 2, 3, 3, 3, 3, 5, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr569878373 : Nat.Prime 569878373 := 
  lucas 2 [2, 2, 7, 739, 27541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr739, pr27541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079464040975501633 : Extra.Classified 1079464040975501633 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 7477, 36191, 569878373] ⟨pr7, pr7477, pr36191, pr569878373, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr242491 : Nat.Prime 242491 := 
  lucas 3 [2, 3, 5, 59, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1564066951 : Nat.Prime 1564066951 := 
  lucas 15 [2, 3, 5, 5, 43, 242491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr43, pr242491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr9437 : Nat.Prime 9437 := by norm_num
theorem pr14022094825757651 : Nat.Prime 14022094825757651 := 
  lucas 2 [2, 5, 5, 19, 9437, 1564066951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr19, pr9437, pr1564066951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079701301583339131 : Extra.Classified 1079701301583339131 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 11, 14022094825757651] ⟨pr7, pr11, pr14022094825757651, trivial⟩ (by decide +kernel)⟩
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr549443 : Nat.Prime 549443 := 
  lucas 2 [2, 19, 19, 761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1999 : Nat.Prime 1999 := by norm_num
theorem pr19991 : Nat.Prime 19991 := 
  lucas 11 [2, 5, 1999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39983 : Nat.Prime 39983 := 
  lucas 5 [2, 19991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1679287 : Nat.Prime 1679287 := 
  lucas 3 [2, 3, 7, 39983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr39983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr21193787029628771 : Nat.Prime 21193787029628771 := 
  lucas 2 [2, 5, 2297, 549443, 1679287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2297, pr549443, pr1679287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1080883138511067329 : Extra.Classified 1080883138511067329 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 21193787029628771] ⟨pr3, pr17, pr21193787029628771, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr34603 : Nat.Prime 34603 := 
  lucas 2 [2, 3, 73, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr207619 : Nat.Prime 207619 := 
  lucas 3 [2, 3, 34603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr34603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24499043 : Nat.Prime 24499043 := 
  lucas 2 [2, 59, 207619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr207619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr8429 : Nat.Prime 8429 := by norm_num
theorem pr668605139 : Nat.Prime 668605139 := 
  lucas 2 [2, 17, 2333, 8429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2333, pr8429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1081092279325210483 : Nat.Prime 1081092279325210483 := 
  lucas 3 [2, 3, 11, 24499043, 668605139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr24499043, pr668605139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1081092279325211507 : Extra.Classified 1081092279325211507 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1081092279325210483] ⟨pr1081092279325210483, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr251429 : Nat.Prime 251429 := 
  lucas 2 [2, 2, 239, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr239, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5028581 : Nat.Prime 5028581 := 
  lucas 2 [2, 2, 5, 251429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr251429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7823 : Nat.Prime 7823 := by norm_num
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr215034024077 : Nat.Prime 215034024077 := 
  lucas 2 [2, 2, 2063, 3331, 7823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2063, pr3331, pr7823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1081316007827161121 : Extra.Classified 1081316007827161121 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5028581, 215034024077] ⟨pr5028581, pr215034024077, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr2219141 : Nat.Prime 2219141 := 
  lucas 3 [2, 2, 5, 7, 11, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4438283 : Nat.Prime 4438283 := 
  lucas 2 [2, 2219141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2219141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr62983 : Nat.Prime 62983 := 
  lucas 5 [2, 3, 3, 3499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13478363 : Nat.Prime 13478363 := 
  lucas 2 [2, 107, 62983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr62983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8255268933160603 : Nat.Prime 8255268933160603 := 
  lucas 2 [2, 3, 23, 4438283, 13478363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr4438283, pr13478363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1081440230244039121 : Extra.Classified 1081440230244039121 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [131, 8255268933160603] ⟨pr131, pr8255268933160603, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr9791 : Nat.Prime 9791 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr4347281 : Nat.Prime 4347281 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 7, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr660786713 : Nat.Prime 660786713 := 
  lucas 3 [2, 2, 2, 19, 4347281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr4347281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1082087222031028723 : Extra.Classified 1082087222031028723 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 197, 283, 9791, 660786713] ⟨pr3, pr197, pr283, pr9791, pr660786713, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr5923 : Nat.Prime 5923 := by norm_num
theorem pr9043 : Nat.Prime 9043 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr94065287 : Nat.Prime 94065287 := 
  lucas 5 [2, 7, 743, 9043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr743, pr9043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44775076613 : Nat.Prime 44775076613 := 
  lucas 2 [2, 2, 7, 17, 94065287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr94065287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1082292540196278721 : Extra.Classified 1082292540196278721 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 11, 53, 5923, 44775076613] ⟨pr7, pr11, pr53, pr5923, pr44775076613, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr148961 : Nat.Prime 148961 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 7, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr38851 : Nat.Prime 38851 := 
  lucas 3 [2, 3, 5, 5, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr699319 : Nat.Prime 699319 := 
  lucas 3 [2, 3, 3, 38851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr38851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1082429474175802631 : Extra.Classified 1082429474175802631 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 929, 2237, 148961, 699319] ⟨pr5, pr929, pr2237, pr148961, pr699319, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr812701 : Nat.Prime 812701 := 
  lucas 6 [2, 2, 3, 3, 3, 5, 5, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr5, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24381031 : Nat.Prime 24381031 := 
  lucas 11 [2, 3, 5, 812701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr812701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr225481869945751 : Nat.Prime 225481869945751 := 
  lucas 3 [2, 3, 5, 5, 5, 11, 19, 59, 24381031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr11, pr19, pr59, pr24381031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1082989421349443077 : Extra.Classified 1082989421349443077 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 1601, 225481869945751] ⟨pr3, pr1601, pr225481869945751, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr23873 : Nat.Prime 23873 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr63809 : Nat.Prime 63809 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr126469439 : Nat.Prime 126469439 := 
  lucas 13 [2, 991, 63809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr991, pr63809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr96369712519 : Nat.Prime 96369712519 := 
  lucas 3 [2, 3, 127, 126469439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr127, pr126469439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1083598683221027009 : Extra.Classified 1083598683221027009 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 157, 23873, 96369712519] ⟨pr3, pr157, pr23873, pr96369712519, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr17065403 : Nat.Prime 17065403 := 
  lucas 2 [2, 23, 349, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr349, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr728931623743 : Nat.Prime 728931623743 := 
  lucas 3 [2, 3, 3, 3, 7, 113, 17065403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr113, pr17065403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1084620369933026921 : Extra.Classified 1084620369933026921 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 17, 73, 109, 728931623743] ⟨pr11, pr17, pr73, pr109, pr728931623743, trivial⟩ (by decide +kernel)⟩
theorem pr28751 : Nat.Prime 28751 := 
  lucas 14 [2, 5, 5, 5, 5, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr21839 : Nat.Prime 21839 := 
  lucas 11 [2, 61, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1048273 : Nat.Prime 1048273 := 
  lucas 11 [2, 2, 2, 2, 3, 21839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr21839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1371982870281007 : Nat.Prime 1371982870281007 := 
  lucas 5 [2, 3, 3, 3, 3, 281, 28751, 1048273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr281, pr28751, pr1048273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr362203477754185849 : Nat.Prime 362203477754185849 := 
  lucas 7 [2, 2, 2, 3, 11, 1371982870281007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr1371982870281007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1086610433262558059 : Extra.Classified 1086610433262558059 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 362203477754185849] ⟨pr3, pr362203477754185849, trivial⟩ (by decide +kernel)⟩
theorem pr90679 : Nat.Prime 90679 := 
  lucas 3 [2, 3, 7, 17, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294251 : Nat.Prime 294251 := 
  lucas 2 [2, 5, 5, 5, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr588503 : Nat.Prime 588503 := 
  lucas 5 [2, 294251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr294251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89452457 : Nat.Prime 89452457 := 
  lucas 5 [2, 2, 2, 19, 588503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr588503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr3994410014879 : Nat.Prime 3994410014879 := 
  lucas 7 [2, 83, 269, 89452457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr269, pr89452457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1086627317217640571 : Extra.Classified 1086627317217640571 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 90679, 3994410014879] ⟨pr3, pr90679, pr3994410014879, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147949 : Nat.Prime 147949 := 
  lucas 6 [2, 2, 3, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr651617 : Nat.Prime 651617 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1088351318058001391 : Extra.Classified 1088351318058001391 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 31, 109, 257, 147949, 651617] ⟨pr13, pr31, pr109, pr257, pr147949, pr651617, trivial⟩ (by decide +kernel)⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr28087 : Nat.Prime 28087 := 
  lucas 3 [2, 3, 31, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292050760613 : Nat.Prime 292050760613 := 
  lucas 2 [2, 2, 13, 359, 557, 28087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr359, pr557, pr28087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67171674940991 : Nat.Prime 67171674940991 := 
  lucas 11 [2, 5, 23, 292050760613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr292050760613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1088516992418759171 : Extra.Classified 1088516992418759171 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 7, 463, 67171674940991] ⟨pr5, pr7, pr463, pr67171674940991, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2402791 : Nat.Prime 2402791 := 
  lucas 6 [2, 3, 5, 13, 61, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr61, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr7419553 : Nat.Prime 7419553 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 7, 61, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr61, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr454195356449 : Nat.Prime 454195356449 := 
  lucas 6 [2, 2, 2, 2, 2, 1913, 7419553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1913, pr7419553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1091336514717451207 : Extra.Classified 1091336514717451207 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2402791, 454195356449] ⟨pr2402791, pr454195356449, trivial⟩ (by decide +kernel)⟩
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr33359 : Nat.Prime 33359 := 
  lucas 7 [2, 13, 1283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9767 : Nat.Prime 9767 := by norm_num
theorem pr58603 : Nat.Prime 58603 := 
  lucas 2 [2, 3, 9767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21683111 : Nat.Prime 21683111 := 
  lucas 13 [2, 5, 37, 58603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr58603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8180994414079 : Nat.Prime 8180994414079 := 
  lucas 3 [2, 3, 3, 3, 3, 17, 137, 21683111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr17, pr137, pr21683111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32723977656317 : Nat.Prime 32723977656317 := 
  lucas 2 [2, 2, 8180994414079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8180994414079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1091639170637095187 : Extra.Classified 1091639170637095187 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [33359, 32723977656317] ⟨pr33359, pr32723977656317, trivial⟩ (by decide +kernel)⟩
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr26656734981353 : Nat.Prime 26656734981353 := 
  lucas 5 [2, 2, 2, 7, 61, 1427, 1783, 3067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr61, pr1427, pr1783, pr3067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1091939835041162941 : Extra.Classified 1091939835041162941 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [13, 23, 137, 26656734981353] ⟨pr13, pr23, pr137, pr26656734981353, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr24443 : Nat.Prime 24443 := 
  lucas 2 [2, 11, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr806903 : Nat.Prime 806903 := 
  lucas 5 [2, 103, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78892520117 : Nat.Prime 78892520117 := 
  lucas 2 [2, 2, 24443, 806903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr24443, pr806903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1092045963071017291 : Extra.Classified 1092045963071017291 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 17, 293, 397, 78892520117] ⟨pr7, pr17, pr293, pr397, pr78892520117, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr88657 : Nat.Prime 88657 := 
  lucas 5 [2, 2, 2, 2, 3, 1847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1418513 : Nat.Prime 1418513 := 
  lucas 3 [2, 2, 2, 2, 88657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr88657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176303 : Nat.Prime 176303 := 
  lucas 15 [2, 7, 7, 7, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr7, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr638216861 : Nat.Prime 638216861 := 
  lucas 2 [2, 2, 5, 181, 176303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr181, pr176303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1092719929376265467 : Extra.Classified 1092719929376265467 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 71, 1418513, 638216861] ⟨pr17, pr71, pr1418513, pr638216861, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr135197 : Nat.Prime 135197 := 
  lucas 2 [2, 2, 73, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr4049 : Nat.Prime 4049 := by norm_num
theorem pr1408444651 : Nat.Prime 1408444651 := 
  lucas 2 [2, 3, 3, 5, 5, 773, 4049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr773, pr4049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92957346967 : Nat.Prime 92957346967 := 
  lucas 3 [2, 3, 11, 1408444651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1408444651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1093377236097082477 : Extra.Classified 1093377236097082477 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 29, 135197, 92957346967] ⟨pr3, pr29, pr135197, pr92957346967, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr311371 : Nat.Prime 311371 := 
  lucas 2 [2, 3, 5, 97, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr97, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24286939 : Nat.Prime 24286939 := 
  lucas 10 [2, 3, 13, 311371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr311371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4127 : Nat.Prime 4127 := by norm_num
theorem pr290565563 : Nat.Prime 290565563 := 
  lucas 2 [2, 7, 47, 107, 4127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr47, pr107, pr4127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1093826956132657091 : Extra.Classified 1093826956132657091 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 31, 24286939, 290565563] ⟨pr5, pr31, pr24286939, pr290565563, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1079281312801830839, 1079464040975501633, 1079701301583339131, 1080883138511067329, 1081092279325211507, 1081316007827161121, 1081440230244039121, 1082087222031028723, 1082292540196278721, 1082429474175802631, 1082989421349443077, 1083598683221027009, 1084620369933026921, 1086610433262558059, 1086627317217640571, 1088351318058001391, 1088516992418759171, 1091336514717451207, 1091639170637095187, 1091939835041162941, 1092045963071017291, 1092719929376265467, 1093377236097082477, 1093826956132657091]
theorem checked : Safe Extra.Classified entries :=
  cons item1079281312801830839 (
  cons item1079464040975501633 (
  cons item1079701301583339131 (
  cons item1080883138511067329 (
  cons item1081092279325211507 (
  cons item1081316007827161121 (
  cons item1081440230244039121 (
  cons item1082087222031028723 (
  cons item1082292540196278721 (
  cons item1082429474175802631 (
  cons item1082989421349443077 (
  cons item1083598683221027009 (
  cons item1084620369933026921 (
  cons item1086610433262558059 (
  cons item1086627317217640571 (
  cons item1088351318058001391 (
  cons item1088516992418759171 (
  cons item1091336514717451207 (
  cons item1091639170637095187 (
  cons item1091939835041162941 (
  cons item1092045963071017291 (
  cons item1092719929376265467 (
  cons item1093377236097082477 (
  cons item1093826956132657091 (nil))))))))))))))))))))))))
end Sieve.Check15b59
