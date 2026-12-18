import Extra
namespace Sieve.Check15b61
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr3407 : Nat.Prime 3407 := by norm_num
theorem pr2132783 : Nat.Prime 2132783 := 
  lucas 5 [2, 313, 3407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr313, pr3407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13011887273569 : Nat.Prime 13011887273569 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 103, 617, 2132783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr103, pr617, pr2132783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1113075873042913991 : Extra.Classified 1113075873042913991 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [131, 653, 13011887273569] ⟨pr131, pr653, pr13011887273569, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr4229 : Nat.Prime 4229 := by norm_num
theorem pr2309 : Nat.Prime 2309 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr46181 : Nat.Prime 46181 := 
  lucas 2 [2, 2, 5, 2309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr72175601 : Nat.Prime 72175601 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 7, 149, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr7, pr149, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1113572553416964103 : Extra.Classified 1113572553416964103 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [79, 4229, 46181, 72175601] ⟨pr79, pr4229, pr46181, pr72175601, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr155137 : Nat.Prime 155137 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr72277 : Nat.Prime 72277 := 
  lucas 5 [2, 2, 3, 19, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr289109 : Nat.Prime 289109 := 
  lucas 2 [2, 2, 72277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr72277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr74268527270684309 : Nat.Prime 74268527270684309 := 
  lucas 2 [2, 2, 503, 823, 155137, 289109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr503, pr823, pr155137, pr289109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1114027909060264699 : Extra.Classified 1114027909060264699 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 74268527270684309] ⟨pr3, pr5, pr74268527270684309, trivial⟩ (by decide +kernel)⟩
theorem pr7757 : Nat.Prime 7757 := by norm_num
theorem pr12289 : Nat.Prime 12289 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr28964042413 : Nat.Prime 28964042413 := 
  lucas 2 [2, 2, 3, 197, 997, 12289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr197, pr997, pr12289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr143835434622959 : Nat.Prime 143835434622959 := 
  lucas 7 [2, 13, 191, 28964042413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr191, pr28964042413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1115731466370293987 : Extra.Classified 1115731466370293987 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7757, 143835434622959] ⟨pr7757, pr143835434622959, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr27701 : Nat.Prime 27701 := 
  lucas 2 [2, 2, 5, 5, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr166207 : Nat.Prime 166207 := 
  lucas 3 [2, 3, 27701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11243 : Nat.Prime 11243 := 
  lucas 5 [2, 7, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11211991807 : Nat.Prime 11211991807 := 
  lucas 3 [2, 3, 11243, 166207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11243, pr166207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14306501545733 : Nat.Prime 14306501545733 := 
  lucas 2 [2, 2, 11, 29, 11211991807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr29, pr11211991807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1115921427068719741 : Extra.Classified 1115921427068719741 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 1013, 14306501545733] ⟨pr7, pr11, pr1013, pr14306501545733, trivial⟩ (by decide +kernel)⟩
theorem pr8741 : Nat.Prime 8741 := by norm_num
theorem pr367123 : Nat.Prime 367123 := 
  lucas 5 [2, 3, 7, 8741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr8741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr253342217627 : Nat.Prime 253342217627 := 
  lucas 2 [2, 53, 439, 773, 7043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr439, pr773, pr7043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1116093059542525453 : Nat.Prime 1116093059542525453 := 
  lucas 14 [2, 2, 3, 367123, 253342217627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr367123, pr253342217627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1116093059542541837 : Extra.Classified 1116093059542541837 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1116093059542525453] ⟨pr1116093059542525453, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr29131 : Nat.Prime 29131 := 
  lucas 2 [2, 3, 5, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr518237 : Nat.Prime 518237 := 
  lucas 2 [2, 2, 23, 43, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr43, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372300946905826061 : Nat.Prime 372300946905826061 := 
  lucas 2 [2, 2, 5, 577, 2137, 29131, 518237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr577, pr2137, pr29131, pr518237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1116902840717480231 : Extra.Classified 1116902840717480231 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 372300946905826061] ⟨pr3, pr372300946905826061, trivial⟩ (by decide +kernel)⟩
theorem pr24443 : Nat.Prime 24443 := 
  lucas 2 [2, 11, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr342203 : Nat.Prime 342203 := 
  lucas 5 [2, 7, 24443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr24443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr174224444579 : Nat.Prime 174224444579 := 
  lucas 2 [2, 277, 919, 342203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr277, pr919, pr342203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3010598402325121 : Nat.Prime 3010598402325121 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 174224444579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr174224444579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1116932007262628083 : Extra.Classified 1116932007262628083 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 53, 3010598402325121] ⟨pr7, pr53, pr3010598402325121, trivial⟩ (by decide +kernel)⟩
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr20921 : Nat.Prime 20921 := 
  lucas 3 [2, 2, 2, 5, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41843 : Nat.Prime 41843 := 
  lucas 2 [2, 20921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr11983981 : Nat.Prime 11983981 := 
  lucas 2 [2, 2, 3, 5, 17, 31, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr31, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5009304059 : Nat.Prime 5009304059 := 
  lucas 2 [2, 11, 19, 11983981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr11983981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1117400575227869459 : Extra.Classified 1117400575227869459 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 1777, 41843, 5009304059] ⟨pr3, pr1777, pr41843, pr5009304059, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr16063 : Nat.Prime 16063 := 
  lucas 5 [2, 3, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7067462993 : Nat.Prime 7067462993 := 
  lucas 3 [2, 2, 2, 2, 107, 257, 16063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr107, pr257, pr16063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42404777959 : Nat.Prime 42404777959 := 
  lucas 3 [2, 3, 7067462993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7067462993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157915393119317 : Nat.Prime 157915393119317 := 
  lucas 3 [2, 2, 7, 7, 19, 42404777959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr42404777959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1117567237105407433 : Extra.Classified 1117567237105407433 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 337, 157915393119317] ⟨pr3, pr7, pr337, pr157915393119317, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr3209 : Nat.Prime 3209 := by norm_num
theorem pr3144821 : Nat.Prime 3144821 := 
  lucas 2 [2, 2, 5, 7, 7, 3209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr3209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26907088477 : Nat.Prime 26907088477 := 
  lucas 5 [2, 2, 3, 23, 31, 3144821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr31, pr3144821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1117567434722411317 : Extra.Classified 1117567434722411317 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 37, 593, 631, 26907088477] ⟨pr3, pr37, pr593, pr631, pr26907088477, trivial⟩ (by decide +kernel)⟩
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr1754059861 : Nat.Prime 1754059861 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 7, 7, 19, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr7, pr19, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr4820156498029 : Nat.Prime 4820156498029 := 
  lucas 6 [2, 2, 3, 229, 1754059861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr229, pr1754059861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65766215259107677 : Nat.Prime 65766215259107677 := 
  lucas 2 [2, 2, 3, 3, 379, 4820156498029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr379, pr4820156498029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1118025659404830541 : Extra.Classified 1118025659404830541 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 65766215259107677] ⟨pr17, pr65766215259107677, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr58657 : Nat.Prime 58657 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 13, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10753 : Nat.Prime 10753 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43013 : Nat.Prime 43013 := 
  lucas 2 [2, 2, 10753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr10753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9118757 : Nat.Prime 9118757 := 
  lucas 2 [2, 2, 53, 43013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr43013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr4909 : Nat.Prime 4909 := by norm_num
theorem pr1118557002938226667 : Nat.Prime 1118557002938226667 := 
  lucas 3 [2, 3, 71, 4909, 58657, 9118757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr4909, pr58657, pr9118757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1118557002938226923 : Extra.Classified 1118557002938226923 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1118557002938226667] ⟨pr1118557002938226667, trivial⟩ (by decide +kernel)⟩
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr28619 : Nat.Prime 28619 := 
  lucas 2 [2, 41, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr508789 : Nat.Prime 508789 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1118757827390515229 : Extra.Classified 1118757827390515229 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 1061, 2069, 28619, 508789] ⟨pr5, pr7, pr1061, pr2069, pr28619, pr508789, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr222059317 : Nat.Prime 222059317 := 
  lucas 2 [2, 2, 3, 71, 263, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr71, pr263, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr53297703758294273 : Nat.Prime 53297703758294273 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 113, 8297, 222059317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr113, pr8297, pr222059317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1119251778924180757 : Extra.Classified 1119251778924180757 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 53297703758294273] ⟨pr3, pr7, pr53297703758294273, trivial⟩ (by decide +kernel)⟩
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr395309 : Nat.Prime 395309 := 
  lucas 2 [2, 2, 37, 2671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr2671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr404652350378659 : Nat.Prime 404652350378659 := 
  lucas 2 [2, 3, 23, 29, 31, 37, 223, 395309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr29, pr31, pr37, pr223, pr395309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1119673053497749709 : Extra.Classified 1119673053497749709 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [2767, 404652350378659] ⟨pr2767, pr404652350378659, trivial⟩ (by decide +kernel)⟩
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr175891 : Nat.Prime 175891 := 
  lucas 3 [2, 3, 5, 11, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10613 : Nat.Prime 10613 := 
  lucas 2 [2, 2, 7, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1258176817343 : Nat.Prime 1258176817343 := 
  lucas 5 [2, 337, 10613, 175891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr337, pr10613, pr175891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14187201792359669 : Nat.Prime 14187201792359669 := 
  lucas 2 [2, 2, 2819, 1258176817343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2819, pr1258176817343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1120788941596413853 : Extra.Classified 1120788941596413853 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [79, 14187201792359669] ⟨pr79, pr14187201792359669, trivial⟩ (by decide +kernel)⟩
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr49547 : Nat.Prime 49547 := 
  lucas 2 [2, 7, 3539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr40642489 : Nat.Prime 40642489 := 
  lucas 7 [2, 2, 2, 3, 3, 31, 131, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr31, pr131, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3233028714973 : Nat.Prime 3233028714973 := 
  lucas 6 [2, 2, 3, 7, 947, 40642489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr947, pr40642489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1121308116185370649 : Extra.Classified 1121308116185370649 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 49547, 3233028714973] ⟨pr7, pr49547, pr3233028714973, trivial⟩ (by decide +kernel)⟩
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr10313 : Nat.Prime 10313 := 
  lucas 3 [2, 2, 2, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12401 : Nat.Prime 12401 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8377 : Nat.Prime 8377 := by norm_num
theorem pr636653 : Nat.Prime 636653 := 
  lucas 2 [2, 2, 19, 8377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr8377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8767985117 : Nat.Prime 8767985117 := 
  lucas 2 [2, 2, 11, 313, 636653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr313, pr636653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1121350882574612533 : Extra.Classified 1121350882574612533 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [10313, 12401, 8767985117] ⟨pr10313, pr12401, pr8767985117, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr393401 : Nat.Prime 393401 := 
  lucas 11 [2, 2, 2, 5, 5, 7, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr7, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr786803 : Nat.Prime 786803 := 
  lucas 2 [2, 393401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr393401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr66580957 : Nat.Prime 66580957 := 
  lucas 5 [2, 2, 3, 3, 13, 113, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr113, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1121533944474475687 : Extra.Classified 1121533944474475687 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [79, 271, 786803, 66580957] ⟨pr79, pr271, pr786803, pr66580957, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr27487 : Nat.Prime 27487 := 
  lucas 3 [2, 3, 3, 3, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319377 : Nat.Prime 1319377 := 
  lucas 7 [2, 2, 2, 2, 3, 27487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr27487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5277509 : Nat.Prime 5277509 := 
  lucas 2 [2, 2, 1319377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1319377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16001 : Nat.Prime 16001 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4428276751 : Nat.Prime 4428276751 := 
  lucas 3 [2, 3, 3, 3, 5, 5, 5, 41, 16001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr5, pr41, pr16001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1121772979578876433 : Nat.Prime 1121772979578876433 := 
  lucas 5 [2, 2, 2, 2, 3, 5277509, 4428276751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5277509, pr4428276751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1121772979578876437 : Extra.Classified 1121772979578876437 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1121772979578876433] ⟨pr1121772979578876433, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr3860029 : Nat.Prime 3860029 := 
  lucas 2 [2, 2, 3, 3, 3, 103, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr103, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr8017 : Nat.Prime 8017 := by norm_num
theorem pr24229987543 : Nat.Prime 24229987543 := 
  lucas 5 [2, 3, 3, 3, 97, 577, 8017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr97, pr577, pr8017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96919950173 : Nat.Prime 96919950173 := 
  lucas 2 [2, 2, 24229987543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr24229987543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1122341455039005083 : Extra.Classified 1122341455039005083 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 3860029, 96919950173] ⟨pr3, pr3860029, pr96919950173, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr16127 : Nat.Prime 16127 := 
  lucas 5 [2, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20126497 : Nat.Prime 20126497 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 13, 16127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr16127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr201264971 : Nat.Prime 201264971 := 
  lucas 2 [2, 5, 20126497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr20126497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29384685767 : Nat.Prime 29384685767 := 
  lucas 5 [2, 73, 201264971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr201264971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14516034768899 : Nat.Prime 14516034768899 := 
  lucas 2 [2, 13, 19, 29384685767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr29384685767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr53477072088623917 : Nat.Prime 53477072088623917 := 
  lucas 2 [2, 2, 3, 307, 14516034768899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr307, pr14516034768899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1123018513861102289 : Extra.Classified 1123018513861102289 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 53477072088623917] ⟨pr3, pr7, pr53477072088623917, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr722921 : Nat.Prime 722921 := 
  lucas 6 [2, 2, 2, 5, 11, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8675053 : Nat.Prime 8675053 := 
  lucas 2 [2, 2, 3, 722921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr722921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr6730198871066677 : Nat.Prime 6730198871066677 := 
  lucas 5 [2, 2, 3, 3, 41, 353, 1489, 8675053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr353, pr1489, pr8675053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1123943211468135571 : Extra.Classified 1123943211468135571 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [167, 6730198871066677] ⟨pr167, pr6730198871066677, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1113075873042913991, 1113572553416964103, 1114027909060264699, 1115731466370293987, 1115921427068719741, 1116093059542541837, 1116902840717480231, 1116932007262628083, 1117400575227869459, 1117567237105407433, 1117567434722411317, 1118025659404830541, 1118557002938226923, 1118757827390515229, 1119251778924180757, 1119673053497749709, 1120788941596413853, 1121308116185370649, 1121350882574612533, 1121533944474475687, 1121772979578876437, 1122341455039005083, 1123018513861102289, 1123943211468135571]
theorem checked : Safe Extra.Classified entries :=
  cons item1113075873042913991 (
  cons item1113572553416964103 (
  cons item1114027909060264699 (
  cons item1115731466370293987 (
  cons item1115921427068719741 (
  cons item1116093059542541837 (
  cons item1116902840717480231 (
  cons item1116932007262628083 (
  cons item1117400575227869459 (
  cons item1117567237105407433 (
  cons item1117567434722411317 (
  cons item1118025659404830541 (
  cons item1118557002938226923 (
  cons item1118757827390515229 (
  cons item1119251778924180757 (
  cons item1119673053497749709 (
  cons item1120788941596413853 (
  cons item1121308116185370649 (
  cons item1121350882574612533 (
  cons item1121533944474475687 (
  cons item1121772979578876437 (
  cons item1122341455039005083 (
  cons item1123018513861102289 (
  cons item1123943211468135571 (nil))))))))))))))))))))))))
end Sieve.Check15b61
