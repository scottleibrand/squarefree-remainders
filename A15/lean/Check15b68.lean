import Extra
namespace Sieve.Check15b68
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr5431 : Nat.Prime 5431 := by norm_num
theorem pr325861 : Nat.Prime 325861 := 
  lucas 2 [2, 2, 3, 5, 5431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr34391993 : Nat.Prime 34391993 := 
  lucas 3 [2, 2, 2, 23, 409, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr409, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1211152694600487179 : Extra.Classified 1211152694600487179 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [67, 1613, 325861, 34391993] ⟨pr67, pr1613, pr325861, pr34391993, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr157243 : Nat.Prime 157243 := 
  lucas 3 [2, 3, 73, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr581429 : Nat.Prime 581429 := 
  lucas 2 [2, 2, 137, 1061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr137, pr1061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1162859 : Nat.Prime 1162859 := 
  lucas 2 [2, 581429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr581429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr16280027 : Nat.Prime 16280027 := 
  lucas 2 [2, 7, 1162859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1162859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1211392677931748617 : Extra.Classified 1211392677931748617 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 31, 43, 71, 157243, 16280027] ⟨pr5, pr31, pr43, pr71, pr157243, pr16280027, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr851131 : Nat.Prime 851131 := 
  lucas 2 [2, 3, 3, 5, 7, 7, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr7, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr641471 : Nat.Prime 641471 := 
  lucas 17 [2, 5, 23, 2789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr2789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4033569649 : Nat.Prime 4033569649 := 
  lucas 19 [2, 2, 2, 2, 3, 131, 641471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr131, pr641471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1211882947629825739 : Extra.Classified 1211882947629825739 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [353, 851131, 4033569649] ⟨pr353, pr851131, pr4033569649, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr120097 : Nat.Prime 120097 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr15787 : Nat.Prime 15787 := 
  lucas 2 [2, 3, 3, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr169343 : Nat.Prime 169343 := 
  lucas 5 [2, 227, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr481215229381 : Nat.Prime 481215229381 := 
  lucas 2 [2, 2, 3, 3, 5, 15787, 169343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr15787, pr169343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1213642613462369609 : Extra.Classified 1213642613462369609 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 120097, 481215229381] ⟨pr3, pr7, pr120097, pr481215229381, trivial⟩ (by decide +kernel)⟩
theorem pr4289 : Nat.Prime 4289 := by norm_num
theorem pr40867 : Nat.Prime 40867 := 
  lucas 2 [2, 3, 7, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163469 : Nat.Prime 163469 := 
  lucas 2 [2, 2, 40867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr40867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4657 : Nat.Prime 4657 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr242819629491058817 : Nat.Prime 242819629491058817 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 83, 4289, 4657, 163469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr83, pr4289, pr4657, pr163469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1214098147455294341 : Extra.Classified 1214098147455294341 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 242819629491058817] ⟨pr5, pr242819629491058817, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr6473 : Nat.Prime 6473 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr29717 : Nat.Prime 29717 := 
  lucas 2 [2, 2, 17, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr168740436383 : Nat.Prime 168740436383 := 
  lucas 5 [2, 7, 61, 61, 109, 29717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61, pr61, pr109, pr29717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1215681868159067999 : Extra.Classified 1215681868159067999 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 53, 6473, 168740436383] ⟨pr3, pr7, pr53, pr6473, pr168740436383, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr27143 : Nat.Prime 27143 := 
  lucas 5 [2, 41, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr11617 : Nat.Prime 11617 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr34339853 : Nat.Prime 34339853 := 
  lucas 2 [2, 2, 739, 11617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr739, pr11617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr125477822863 : Nat.Prime 125477822863 := 
  lucas 5 [2, 3, 3, 7, 29, 34339853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr29, pr34339853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1215886502911436021 : Extra.Classified 1215886502911436021 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 17, 27143, 125477822863] ⟨pr3, pr7, pr17, pr27143, pr125477822863, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr138179 : Nat.Prime 138179 := 
  lucas 2 [2, 59, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276359 : Nat.Prime 276359 := 
  lucas 13 [2, 138179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr138179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr45569 : Nat.Prime 45569 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr629115588821 : Nat.Prime 629115588821 := 
  lucas 2 [2, 2, 5, 19, 47, 773, 45569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr47, pr773, pr45569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1217032285076879429 : Extra.Classified 1217032285076879429 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 276359, 629115588821] ⟨pr7, pr276359, pr629115588821, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr55829 : Nat.Prime 55829 := 
  lucas 2 [2, 2, 17, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6529 : Nat.Prime 6529 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr101921 : Nat.Prime 101921 := 
  lucas 11 [2, 2, 2, 2, 2, 5, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr171684089923 : Nat.Prime 171684089923 := 
  lucas 3 [2, 3, 43, 6529, 101921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr6529, pr101921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1217288784151518241 : Extra.Classified 1217288784151518241 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [127, 55829, 171684089923] ⟨pr127, pr55829, pr171684089923, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr8999 : Nat.Prime 8999 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr384623 : Nat.Prime 384623 := 
  lucas 5 [2, 7, 83, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr83, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769247 : Nat.Prime 769247 := 
  lucas 5 [2, 384623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr384623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3966607535191519 : Nat.Prime 3966607535191519 := 
  lucas 3 [2, 3, 7, 7, 1949, 8999, 769247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr1949, pr8999, pr769247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1217748513303797357 : Extra.Classified 1217748513303797357 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [307, 3966607535191519] ⟨pr307, pr3966607535191519, trivial⟩ (by decide +kernel)⟩
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1287199 : Nat.Prime 1287199 := 
  lucas 3 [2, 3, 3, 3, 11, 11, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr11, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2728694544131 : Nat.Prime 2728694544131 := 
  lucas 2 [2, 5, 59, 3593, 1287199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59, pr3593, pr1287199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14685834036513043 : Nat.Prime 14685834036513043 := 
  lucas 2 [2, 3, 3, 13, 23, 2728694544131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr23, pr2728694544131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1218924225030582571 : Extra.Classified 1218924225030582571 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [83, 14685834036513043] ⟨pr83, pr14685834036513043, trivial⟩ (by decide +kernel)⟩
theorem pr7057 : Nat.Prime 7057 := by norm_num
theorem pr4441 : Nat.Prime 4441 := by norm_num
theorem pr26647 : Nat.Prime 26647 := 
  lucas 3 [2, 3, 4441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4051 : Nat.Prime 4051 := by norm_num
theorem pr1012751 : Nat.Prime 1012751 := 
  lucas 17 [2, 5, 5, 5, 4051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr4051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1219804564420351757 : Extra.Classified 1219804564420351757 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 61, 7057, 26647, 1012751] ⟨pr3, pr5, pr7, pr61, pr7057, pr26647, pr1012751, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr15271 : Nat.Prime 15271 := 
  lucas 11 [2, 3, 5, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193597 : Nat.Prime 193597 := 
  lucas 2 [2, 2, 3, 13, 17, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr17, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr5226271 : Nat.Prime 5226271 := 
  lucas 3 [2, 3, 5, 7, 41, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr41, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1220633028733318139 : Extra.Classified 1220633028733318139 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [79, 15271, 193597, 5226271] ⟨pr79, pr15271, pr193597, pr5226271, trivial⟩ (by decide +kernel)⟩
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr27997 : Nat.Prime 27997 := 
  lucas 5 [2, 2, 3, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr47363 : Nat.Prime 47363 := 
  lucas 2 [2, 7, 17, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94727 : Nat.Prime 94727 := 
  lucas 5 [2, 47363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24826809977 : Nat.Prime 24826809977 := 
  lucas 3 [2, 2, 2, 181, 181, 94727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr181, pr181, pr94727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1222639033910955403 : Extra.Classified 1222639033910955403 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1759, 27997, 24826809977] ⟨pr1759, pr27997, pr24826809977, trivial⟩ (by decide +kernel)⟩
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr337837 : Nat.Prime 337837 := 
  lucas 5 [2, 2, 3, 47, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr54779 : Nat.Prime 54779 := 
  lucas 2 [2, 61, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr289254610349491 : Nat.Prime 289254610349491 := 
  lucas 2 [2, 3, 5, 521, 54779, 337837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr521, pr54779, pr337837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1222679237947298489 : Extra.Classified 1222679237947298489 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1409, 289254610349491] ⟨pr3, pr1409, pr289254610349491, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4001 : Nat.Prime 4001 := by norm_num
theorem pr89839 : Nat.Prime 89839 := 
  lucas 7 [2, 3, 3, 7, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2875566713 : Nat.Prime 2875566713 := 
  lucas 3 [2, 2, 2, 4001, 89839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4001, pr89839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22241013230364241 : Nat.Prime 22241013230364241 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 13, 37, 67, 2875566713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr37, pr67, pr2875566713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1223255727670033271 : Extra.Classified 1223255727670033271 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 11, 22241013230364241] ⟨pr5, pr11, pr22241013230364241, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr1237757 : Nat.Prime 1237757 := 
  lucas 2 [2, 2, 13, 13, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44559253 : Nat.Prime 44559253 := 
  lucas 2 [2, 2, 3, 3, 1237757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1237757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr3637015348367 : Nat.Prime 3637015348367 := 
  lucas 5 [2, 37, 1103, 44559253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr1103, pr44559253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1223495600206007171 : Extra.Classified 1223495600206007171 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 113, 229, 3637015348367] ⟨pr13, pr113, pr229, pr3637015348367, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr3637 : Nat.Prime 3637 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr436607 : Nat.Prime 436607 := 
  lucas 5 [2, 199, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1894874381 : Nat.Prime 1894874381 := 
  lucas 2 [2, 2, 5, 7, 31, 436607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr31, pr436607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3789748763 : Nat.Prime 3789748763 := 
  lucas 2 [2, 1894874381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1894874381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1223669033450281181 : Extra.Classified 1223669033450281181 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 101, 293, 3637, 3789748763] ⟨pr3, pr101, pr293, pr3637, pr3789748763, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr9029 : Nat.Prime 9029 := by norm_num
theorem pr18059 : Nat.Prime 18059 := 
  lucas 2 [2, 9029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr2999 : Nat.Prime 2999 := by norm_num
theorem pr1661447 : Nat.Prime 1661447 := 
  lucas 5 [2, 277, 2999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr277, pr2999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1223771708500218299 : Extra.Classified 1223771708500218299 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 31, 271, 971, 18059, 1661447] ⟨pr5, pr31, pr271, pr971, pr18059, pr1661447, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr11497 : Nat.Prime 11497 := 
  lucas 7 [2, 2, 2, 3, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr2785879 : Nat.Prime 2785879 := 
  lucas 3 [2, 3, 3, 37, 47, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr47, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1224657047770807267 : Nat.Prime 1224657047770807267 := 
  lucas 2 [2, 3, 3, 7, 7, 7, 11, 563, 11497, 2785879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr7, pr7, pr11, pr563, pr11497, pr2785879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1224657047770807331 : Extra.Classified 1224657047770807331 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1224657047770807267] ⟨pr1224657047770807267, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr58757 : Nat.Prime 58757 := 
  lucas 2 [2, 2, 37, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7907 : Nat.Prime 7907 := by norm_num
theorem pr7495837 : Nat.Prime 7495837 := 
  lucas 5 [2, 2, 3, 79, 7907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr7907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr33119 : Nat.Prime 33119 := 
  lucas 7 [2, 29, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2979055507237 : Nat.Prime 2979055507237 := 
  lucas 2 [2, 2, 3, 33119, 7495837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr33119, pr7495837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1225282551071070991 : Extra.Classified 1225282551071070991 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 58757, 2979055507237] ⟨pr7, pr58757, pr2979055507237, trivial⟩ (by decide +kernel)⟩
theorem pr58321 : Nat.Prime 58321 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349927 : Nat.Prime 349927 := 
  lucas 3 [2, 3, 58321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr58321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr312989 : Nat.Prime 312989 := 
  lucas 2 [2, 2, 13, 13, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr410931428364857 : Nat.Prime 410931428364857 := 
  lucas 3 [2, 2, 2, 7, 67, 312989, 349927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr67, pr312989, pr349927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5753039997107999 : Nat.Prime 5753039997107999 := 
  lucas 7 [2, 7, 410931428364857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr410931428364857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1225397519384004299 : Extra.Classified 1225397519384004299 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 71, 5753039997107999] ⟨pr3, pr71, pr5753039997107999, trivial⟩ (by decide +kernel)⟩
theorem pr43397 : Nat.Prime 43397 := 
  lucas 2 [2, 2, 19, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr4800487 : Nat.Prime 4800487 := 
  lucas 3 [2, 3, 29, 47, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr47, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9414983931673 : Nat.Prime 9414983931673 := 
  lucas 7 [2, 2, 2, 3, 11, 17, 19, 23, 4800487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr17, pr19, pr23, pr4800487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1225746173048441591 : Extra.Classified 1225746173048441591 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 43397, 9414983931673] ⟨pr3, pr43397, pr9414983931673, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr320521 : Nat.Prime 320521 := 
  lucas 7 [2, 2, 2, 3, 5, 2671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr5147 : Nat.Prime 5147 := by norm_num
theorem pr7373417203 : Nat.Prime 7373417203 := 
  lucas 3 [2, 3, 3, 3, 3, 37, 239, 5147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr37, pr239, pr5147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1226570893712514029 : Extra.Classified 1226570893712514029 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 173, 320521, 7373417203] ⟨pr3, pr173, pr320521, pr7373417203, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1211152694600487179, 1211392677931748617, 1211882947629825739, 1213642613462369609, 1214098147455294341, 1215681868159067999, 1215886502911436021, 1217032285076879429, 1217288784151518241, 1217748513303797357, 1218924225030582571, 1219804564420351757, 1220633028733318139, 1222639033910955403, 1222679237947298489, 1223255727670033271, 1223495600206007171, 1223669033450281181, 1223771708500218299, 1224657047770807331, 1225282551071070991, 1225397519384004299, 1225746173048441591, 1226570893712514029]
theorem checked : Safe Extra.Classified entries :=
  cons item1211152694600487179 (
  cons item1211392677931748617 (
  cons item1211882947629825739 (
  cons item1213642613462369609 (
  cons item1214098147455294341 (
  cons item1215681868159067999 (
  cons item1215886502911436021 (
  cons item1217032285076879429 (
  cons item1217288784151518241 (
  cons item1217748513303797357 (
  cons item1218924225030582571 (
  cons item1219804564420351757 (
  cons item1220633028733318139 (
  cons item1222639033910955403 (
  cons item1222679237947298489 (
  cons item1223255727670033271 (
  cons item1223495600206007171 (
  cons item1223669033450281181 (
  cons item1223771708500218299 (
  cons item1224657047770807331 (
  cons item1225282551071070991 (
  cons item1225397519384004299 (
  cons item1225746173048441591 (
  cons item1226570893712514029 (nil))))))))))))))))))))))))
end Sieve.Check15b68
