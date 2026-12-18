import Extra
namespace Sieve.Check15b130
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7927 : Nat.Prime 7927 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr554891 : Nat.Prime 554891 := 
  lucas 6 [2, 5, 7, 7927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr28156241 : Nat.Prime 28156241 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 137, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr137, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2196186799 : Nat.Prime 2196186799 := 
  lucas 3 [2, 3, 13, 28156241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr28156241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2124096995873253899 : Extra.Classified 2124096995873253899 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 83, 554891, 2196186799] ⟨pr3, pr7, pr83, pr554891, pr2196186799, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr59083 : Nat.Prime 59083 := 
  lucas 2 [2, 3, 43, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236333 : Nat.Prime 236333 := 
  lucas 2 [2, 2, 59083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3181 : Nat.Prime 3181 := by norm_num
theorem pr3473653 : Nat.Prime 3473653 := 
  lucas 6 [2, 2, 3, 7, 13, 3181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr3181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2124620078290886621 : Extra.Classified 2124620078290886621 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 479, 1801, 236333, 3473653] ⟨pr3, pr479, pr1801, pr236333, pr3473653, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr981289 : Nat.Prime 981289 := 
  lucas 19 [2, 2, 2, 3, 3, 3, 7, 11, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4463 : Nat.Prime 4463 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1283831 : Nat.Prime 1283831 := 
  lucas 19 [2, 5, 19, 29, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr29, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr708438607367855743 : Nat.Prime 708438607367855743 := 
  lucas 5 [2, 3, 3, 7, 4463, 981289, 1283831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr4463, pr981289, pr1283831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125315822103567237 : Extra.Classified 2125315822103567237 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 708438607367855743] ⟨pr3, pr708438607367855743, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr10433 : Nat.Prime 10433 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr333857 : Nat.Prime 333857 := 
  lucas 3 [2, 2, 2, 2, 2, 10433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr10433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr14639 : Nat.Prime 14639 := 
  lucas 11 [2, 13, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr167526959321 : Nat.Prime 167526959321 := 
  lucas 3 [2, 2, 2, 5, 7, 23, 1777, 14639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr23, pr1777, pr14639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6366024454199 : Nat.Prime 6366024454199 := 
  lucas 7 [2, 19, 167526959321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr167526959321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125341826205515607 : Extra.Classified 2125341826205515607 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [333857, 6366024454199] ⟨pr333857, pr6366024454199, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr21025751 : Nat.Prime 21025751 := 
  lucas 13 [2, 5, 5, 5, 31, 2713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr31, pr2713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125829054772997337 : Extra.Classified 2125829054772997337 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 83, 257, 293, 2311, 21025751] ⟨pr7, pr83, pr257, pr293, pr2311, pr21025751, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr117251 : Nat.Prime 117251 := 
  lucas 2 [2, 5, 5, 5, 7, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr108961 : Nat.Prime 108961 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1089611 : Nat.Prime 1089611 := 
  lucas 2 [2, 5, 108961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr108961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6537667 : Nat.Prime 6537667 := 
  lucas 5 [2, 3, 1089611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1089611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27595727763013 : Nat.Prime 27595727763013 := 
  lucas 2 [2, 2, 3, 3, 117251, 6537667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr117251, pr6537667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125836888223706471 : Extra.Classified 2125836888223706471 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 7, 31, 71, 27595727763013] ⟨pr5, pr7, pr31, pr71, pr27595727763013, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr78016199 : Nat.Prime 78016199 := 
  lucas 7 [2, 13, 761, 3943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr761, pr3943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr1361932998817747 : Nat.Prime 1361932998817747 := 
  lucas 2 [2, 3, 43, 71, 953, 78016199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr71, pr953, pr78016199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125977411154503323 : Extra.Classified 2125977411154503323 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 223, 1361932998817747] ⟨pr7, pr223, pr1361932998817747, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr12073 : Nat.Prime 12073 := 
  lucas 7 [2, 2, 2, 3, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7459 : Nat.Prime 7459 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr15619147 : Nat.Prime 15619147 := 
  lucas 14 [2, 3, 349, 7459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr349, pr7459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156191471 : Nat.Prime 156191471 := 
  lucas 7 [2, 5, 15619147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15619147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr312382943 : Nat.Prime 312382943 := 
  lucas 5 [2, 156191471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr156191471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2125986797162465239 : Extra.Classified 2125986797162465239 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [313, 1801, 12073, 312382943] ⟨pr313, pr1801, pr12073, pr312382943, trivial⟩ (by decide +kernel)⟩
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr240139 : Nat.Prime 240139 := 
  lucas 2 [2, 3, 3, 3, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13417 : Nat.Prime 13417 := 
  lucas 5 [2, 2, 2, 3, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr63419 : Nat.Prime 63419 := 
  lucas 2 [2, 37, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr887867 : Nat.Prime 887867 := 
  lucas 2 [2, 7, 63419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr63419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95300092313 : Nat.Prime 95300092313 := 
  lucas 3 [2, 2, 2, 13417, 887867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13417, pr887867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2128330004719490167 : Extra.Classified 2128330004719490167 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 240139, 95300092313] ⟨pr3, pr31, pr240139, pr95300092313, trivial⟩ (by decide +kernel)⟩
theorem pr5417 : Nat.Prime 5417 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr8059 : Nat.Prime 8059 := by norm_num
theorem pr2894890346137 : Nat.Prime 2894890346137 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 307, 5417, 8059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr307, pr5417, pr8059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68661009229677367 : Nat.Prime 68661009229677367 := 
  lucas 3 [2, 3, 59, 67, 2894890346137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr67, pr2894890346137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2128491286119998633 : Extra.Classified 2128491286119998633 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 68661009229677367] ⟨pr31, pr68661009229677367, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2459 : Nat.Prime 2459 := by norm_num
theorem pr167213 : Nat.Prime 167213 := 
  lucas 2 [2, 2, 17, 2459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr2459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334427 : Nat.Prime 334427 := 
  lucas 2 [2, 167213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr329393 : Nat.Prime 329393 := 
  lucas 3 [2, 2, 2, 2, 7, 17, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr17, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75788644013969 : Nat.Prime 75788644013969 := 
  lucas 3 [2, 2, 2, 2, 43, 329393, 334427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr329393, pr334427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2128524067132335749 : Extra.Classified 2128524067132335749 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 41, 137, 75788644013969] ⟨pr5, pr41, pr137, pr75788644013969, trivial⟩ (by decide +kernel)⟩
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr31481 : Nat.Prime 31481 := 
  lucas 6 [2, 2, 2, 5, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3670463 : Nat.Prime 3670463 := 
  lucas 5 [2, 31, 53, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr53, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr425791013029133137 : Nat.Prime 425791013029133137 := 
  lucas 10 [2, 2, 2, 2, 3, 7, 11, 997, 31481, 3670463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr997, pr31481, pr3670463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2128955065145665717 : Extra.Classified 2128955065145665717 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 425791013029133137] ⟨pr5, pr425791013029133137, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr6827 : Nat.Prime 6827 := by norm_num
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr1217191 : Nat.Prime 1217191 := 
  lucas 6 [2, 3, 5, 13, 3121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr3121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr315770992367 : Nat.Prime 315770992367 := 
  lucas 5 [2, 19, 6827, 1217191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr6827, pr1217191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2129307903042131533 : Extra.Classified 2129307903042131533 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 79, 5021, 315770992367] ⟨pr17, pr79, pr5021, pr315770992367, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr3342133 : Nat.Prime 3342133 := 
  lucas 2 [2, 2, 3, 3, 17, 43, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr43, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr20425637 : Nat.Prime 20425637 := 
  lucas 2 [2, 2, 7, 11, 17, 47, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr17, pr47, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212549178623 : Nat.Prime 212549178623 := 
  lucas 5 [2, 11, 11, 43, 20425637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr43, pr20425637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2131102871996468609 : Extra.Classified 2131102871996468609 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 3342133, 212549178623] ⟨pr3, pr3342133, pr212549178623, trivial⟩ (by decide +kernel)⟩
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr41792941 : Nat.Prime 41792941 := 
  lucas 6 [2, 2, 3, 3, 5, 7, 41, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr41, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr39229 : Nat.Prime 39229 := 
  lucas 2 [2, 2, 3, 7, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15444045561046381 : Nat.Prime 15444045561046381 := 
  lucas 6 [2, 2, 3, 5, 157, 39229, 41792941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr157, pr39229, pr41792941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92664273366278287 : Nat.Prime 92664273366278287 := 
  lucas 3 [2, 3, 15444045561046381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr15444045561046381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2131278287424400633 : Extra.Classified 2131278287424400633 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [23, 92664273366278287] ⟨pr23, pr92664273366278287, trivial⟩ (by decide +kernel)⟩
theorem pr45863 : Nat.Prime 45863 := 
  lucas 10 [2, 23, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7561 : Nat.Prime 7561 := by norm_num
theorem pr75611 : Nat.Prime 75611 := 
  lucas 2 [2, 5, 7561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15438410948437 : Nat.Prime 15438410948437 := 
  lucas 2 [2, 2, 3, 7, 53, 45863, 75611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr53, pr45863, pr75611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr73548589758353869 : Nat.Prime 73548589758353869 := 
  lucas 10 [2, 2, 3, 397, 15438410948437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr397, pr15438410948437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2132909102992262233 : Extra.Classified 2132909102992262233 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [29, 73548589758353869] ⟨pr29, pr73548589758353869, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr1278559717 : Nat.Prime 1278559717 := 
  lucas 5 [2, 2, 3, 7, 37, 97, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr37, pr97, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42228270333077 : Nat.Prime 42228270333077 := 
  lucas 2 [2, 2, 23, 359, 1278559717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr359, pr1278559717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2132992162794052379 : Extra.Classified 2132992162794052379 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 113, 149, 42228270333077] ⟨pr3, pr113, pr149, pr42228270333077, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr1947091 : Nat.Prime 1947091 := 
  lucas 12 [2, 3, 5, 41, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr279047 : Nat.Prime 279047 := 
  lucas 5 [2, 41, 41, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr41, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134745815764697 : Nat.Prime 134745815764697 := 
  lucas 3 [2, 2, 2, 31, 279047, 1947091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr279047, pr1947091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2134508467528565689 : Extra.Classified 2134508467528565689 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 31, 73, 134745815764697] ⟨pr7, pr31, pr73, pr134745815764697, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr12011 : Nat.Prime 12011 := 
  lucas 2 [2, 5, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr9875241347 : Nat.Prime 9875241347 := 
  lucas 2 [2, 47, 331, 433, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr331, pr433, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2135126040262525073 : Extra.Classified 2135126040262525073 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [47, 383, 12011, 9875241347] ⟨pr47, pr383, pr12011, pr9875241347, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr76387 : Nat.Prime 76387 := 
  lucas 3 [2, 3, 29, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr614291 : Nat.Prime 614291 := 
  lucas 2 [2, 5, 47, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1228583 : Nat.Prime 1228583 := 
  lucas 5 [2, 614291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr614291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1813388509 : Nat.Prime 1813388509 := 
  lucas 6 [2, 2, 3, 3, 41, 1228583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr1228583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr594791430953 : Nat.Prime 594791430953 := 
  lucas 3 [2, 2, 2, 41, 1813388509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr1813388509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2135413652701721141 : Extra.Classified 2135413652701721141 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [47, 76387, 594791430953] ⟨pr47, pr76387, pr594791430953, trivial⟩ (by decide +kernel)⟩
theorem pr7027 : Nat.Prime 7027 := by norm_num
theorem pr9377 : Nat.Prime 9377 := by norm_num
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr5426741045333 : Nat.Prime 5426741045333 := 
  lucas 2 [2, 2, 43, 859, 3917, 9377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr859, pr3917, pr9377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr303897498538649 : Nat.Prime 303897498538649 := 
  lucas 3 [2, 2, 2, 7, 5426741045333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr5426741045333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2135487722231088571 : Extra.Classified 2135487722231088571 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7027, 303897498538649] ⟨pr7027, pr303897498538649, trivial⟩ (by decide +kernel)⟩
theorem pr1612477 : Nat.Prime 1612477 := 
  lucas 2 [2, 2, 3, 3, 47, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr47, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr19577 : Nat.Prime 19577 := 
  lucas 3 [2, 2, 2, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6147179 : Nat.Prime 6147179 := 
  lucas 2 [2, 157, 19577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157, pr19577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63070056541 : Nat.Prime 63070056541 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 19, 6147179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr19, pr6147179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2135679326782303709 : Extra.Classified 2135679326782303709 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 1612477, 63070056541] ⟨pr3, pr7, pr1612477, pr63070056541, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr24967 : Nat.Prime 24967 := 
  lucas 3 [2, 3, 3, 19, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149803 : Nat.Prime 149803 := 
  lucas 2 [2, 3, 24967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr24967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr47356623179 : Nat.Prime 47356623179 := 
  lucas 2 [2, 263, 601, 149803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr263, pr601, pr149803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3220250376173 : Nat.Prime 3220250376173 := 
  lucas 2 [2, 2, 17, 47356623179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr47356623179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr711997358171850301 : Nat.Prime 711997358171850301 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 67, 3220250376173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr67, pr3220250376173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2135992074515550967 : Extra.Classified 2135992074515550967 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 711997358171850301] ⟨pr3, pr711997358171850301, trivial⟩ (by decide +kernel)⟩
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr335281 : Nat.Prime 335281 := 
  lucas 23 [2, 2, 2, 2, 3, 5, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52303837 : Nat.Prime 52303837 := 
  lucas 2 [2, 2, 3, 13, 335281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr335281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26047310827 : Nat.Prime 26047310827 := 
  lucas 3 [2, 3, 83, 52303837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr52303837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1562838649621 : Nat.Prime 1562838649621 := 
  lucas 2 [2, 2, 3, 5, 26047310827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr26047310827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2136105057527136823 : Extra.Classified 2136105057527136823 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [263, 5197, 1562838649621] ⟨pr263, pr5197, pr1562838649621, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2124096995873253899, 2124620078290886621, 2125315822103567237, 2125341826205515607, 2125829054772997337, 2125836888223706471, 2125977411154503323, 2125986797162465239, 2128330004719490167, 2128491286119998633, 2128524067132335749, 2128955065145665717, 2129307903042131533, 2131102871996468609, 2131278287424400633, 2132909102992262233, 2132992162794052379, 2134508467528565689, 2135126040262525073, 2135413652701721141, 2135487722231088571, 2135679326782303709, 2135992074515550967, 2136105057527136823]
theorem checked : Safe Extra.Classified entries :=
  cons item2124096995873253899 (
  cons item2124620078290886621 (
  cons item2125315822103567237 (
  cons item2125341826205515607 (
  cons item2125829054772997337 (
  cons item2125836888223706471 (
  cons item2125977411154503323 (
  cons item2125986797162465239 (
  cons item2128330004719490167 (
  cons item2128491286119998633 (
  cons item2128524067132335749 (
  cons item2128955065145665717 (
  cons item2129307903042131533 (
  cons item2131102871996468609 (
  cons item2131278287424400633 (
  cons item2132909102992262233 (
  cons item2132992162794052379 (
  cons item2134508467528565689 (
  cons item2135126040262525073 (
  cons item2135413652701721141 (
  cons item2135487722231088571 (
  cons item2135679326782303709 (
  cons item2135992074515550967 (
  cons item2136105057527136823 (nil))))))))))))))))))))))))
end Sieve.Check15b130
