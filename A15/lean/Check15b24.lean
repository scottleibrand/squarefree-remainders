import Extra
namespace Sieve.Check15b24
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr37199 : Nat.Prime 37199 := 
  lucas 7 [2, 7, 2657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr113489 : Nat.Prime 113489 := 
  lucas 3 [2, 2, 2, 2, 41, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr41, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item558871067285526683 : Extra.Classified 558871067285526683 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 61, 149, 971, 37199, 113489] ⟨pr3, pr5, pr61, pr149, pr971, pr37199, pr113489, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr9127 : Nat.Prime 9127 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr19013 : Nat.Prime 19013 := 
  lucas 2 [2, 2, 7, 7, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr266183 : Nat.Prime 266183 := 
  lucas 5 [2, 7, 19013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29280131 : Nat.Prime 29280131 := 
  lucas 2 [2, 5, 11, 266183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr266183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr175680787 : Nat.Prime 175680787 := 
  lucas 3 [2, 3, 29280131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29280131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item559162312766976179 : Extra.Classified 559162312766976179 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [241, 1447, 9127, 175680787] ⟨pr241, pr1447, pr9127, pr175680787, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr15889 : Nat.Prime 15889 := 
  lucas 21 [2, 2, 2, 2, 3, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190669 : Nat.Prime 190669 := 
  lucas 2 [2, 2, 3, 15889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr15889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr11443 : Nat.Prime 11443 := 
  lucas 2 [2, 3, 1907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4202195656843 : Nat.Prime 4202195656843 := 
  lucas 7 [2, 3, 3, 107, 11443, 190669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr107, pr11443, pr190669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17497942715094253 : Nat.Prime 17497942715094253 := 
  lucas 2 [2, 2, 3, 347, 4202195656843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr347, pr4202195656843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr279967083441508049 : Nat.Prime 279967083441508049 := 
  lucas 3 [2, 2, 2, 2, 17497942715094253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17497942715094253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr559934166883016099 : Nat.Prime 559934166883016099 := 
  lucas 2 [2, 279967083441508049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr279967083441508049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item559934166883024291 : Extra.Classified 559934166883024291 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [559934166883016099] ⟨pr559934166883016099, trivial⟩ (by decide +kernel)⟩
theorem pr42337 : Nat.Prime 42337 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr119136319 : Nat.Prime 119136319 := 
  lucas 3 [2, 3, 7, 67, 42337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr67, pr42337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr48649 : Nat.Prime 48649 := 
  lucas 7 [2, 2, 2, 3, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr427527413 : Nat.Prime 427527413 := 
  lucas 2 [2, 2, 13, 13, 13, 48649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr13, pr48649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item560274464820540233 : Extra.Classified 560274464820540233 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 119136319, 427527413] ⟨pr11, pr119136319, pr427527413, trivial⟩ (by decide +kernel)⟩
theorem pr4729 : Nat.Prime 4729 := by norm_num
theorem pr331031 : Nat.Prime 331031 := 
  lucas 7 [2, 5, 7, 4729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr4729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr36779 : Nat.Prime 36779 := 
  lucas 2 [2, 7, 37, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr37, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr441349 : Nat.Prime 441349 := 
  lucas 6 [2, 2, 3, 36779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr36779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr3837661 : Nat.Prime 3837661 := 
  lucas 6 [2, 2, 3, 5, 167, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr167, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item560683042775244391 : Extra.Classified 560683042775244391 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [331031, 441349, 3837661] ⟨pr331031, pr441349, pr3837661, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr6451 : Nat.Prime 6451 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr26489 : Nat.Prime 26489 := 
  lucas 3 [2, 2, 2, 7, 11, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr11, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223853506091 : Nat.Prime 223853506091 := 
  lucas 2 [2, 5, 131, 6451, 26489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr131, pr6451, pr26489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr561070009322579857 : Nat.Prime 561070009322579857 := 
  lucas 10 [2, 2, 2, 2, 3, 11, 47, 101, 223853506091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr47, pr101, pr223853506091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item561070009322579873 : Extra.Classified 561070009322579873 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [561070009322579857] ⟨pr561070009322579857, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr22691 : Nat.Prime 22691 := 
  lucas 2 [2, 5, 2269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41433767 : Nat.Prime 41433767 := 
  lucas 5 [2, 11, 83, 22691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr83, pr22691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr11019517 : Nat.Prime 11019517 := 
  lucas 2 [2, 2, 3, 157, 5849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr157, pr5849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13554005911 : Nat.Prime 13554005911 := 
  lucas 15 [2, 3, 5, 41, 11019517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41, pr11019517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item561593522832996739 : Extra.Classified 561593522832996739 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [41433767, 13554005911] ⟨pr41433767, pr13554005911, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr184321 : Nat.Prime 184321 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr24509377 : Nat.Prime 24509377 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 17, 2503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr17, pr2503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98037509 : Nat.Prime 98037509 := 
  lucas 2 [2, 2, 24509377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr24509377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36140743392779 : Nat.Prime 36140743392779 := 
  lucas 2 [2, 184321, 98037509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr184321, pr98037509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item561952419014321183 : Extra.Classified 561952419014321183 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 71, 73, 36140743392779] ⟨pr3, pr71, pr73, pr36140743392779, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr23027 : Nat.Prime 23027 := 
  lucas 2 [2, 29, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4723 : Nat.Prime 4723 := by norm_num
theorem pr5157517 : Nat.Prime 5157517 := 
  lucas 2 [2, 2, 3, 7, 13, 4723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr4723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20630069 : Nat.Prime 20630069 := 
  lucas 2 [2, 2, 5157517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5157517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item562527373197825373 : Extra.Classified 562527373197825373 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [619, 1913, 23027, 20630069] ⟨pr619, pr1913, pr23027, pr20630069, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr6637 : Nat.Prime 6637 := by norm_num
theorem pr1499963 : Nat.Prime 1499963 := 
  lucas 2 [2, 113, 6637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr6637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6569 : Nat.Prime 6569 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr14307497 : Nat.Prime 14307497 := 
  lucas 5 [2, 2, 2, 7, 239, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr239, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr375943791173 : Nat.Prime 375943791173 := 
  lucas 2 [2, 2, 6569, 14307497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6569, pr14307497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item563901776839242983 : Extra.Classified 563901776839242983 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1499963, 375943791173] ⟨pr1499963, pr375943791173, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr88591 : Nat.Prime 88591 := 
  lucas 15 [2, 3, 5, 2953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr13121322339444373 : Nat.Prime 13121322339444373 := 
  lucas 5 [2, 2, 3, 3, 79, 229, 277, 821, 88591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr79, pr229, pr277, pr821, pr88591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item564216860596124423 : Extra.Classified 564216860596124423 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [43, 13121322339444373] ⟨pr43, pr13121322339444373, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr552751 : Nat.Prime 552751 := 
  lucas 15 [2, 3, 5, 5, 5, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9187 : Nat.Prime 9187 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3608984333 : Nat.Prime 3608984333 := 
  lucas 2 [2, 2, 17, 53, 109, 9187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr53, pr109, pr9187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item564548124831173617 : Extra.Classified 564548124831173617 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [283, 552751, 3608984333] ⟨pr283, pr552751, pr3608984333, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr328291 : Nat.Prime 328291 := 
  lucas 10 [2, 3, 5, 31, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2801 : Nat.Prime 2801 := by norm_num
theorem pr22409 : Nat.Prime 22409 := 
  lucas 3 [2, 2, 2, 2801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313727 : Nat.Prime 313727 := 
  lucas 7 [2, 7, 22409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr22409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr700151516286487 : Nat.Prime 700151516286487 := 
  lucas 6 [2, 3, 11, 103, 313727, 328291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr103, pr313727, pr328291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item565022273643197057 : Extra.Classified 565022273643197057 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 269, 700151516286487] ⟨pr3, pr269, pr700151516286487, trivial⟩ (by decide +kernel)⟩
theorem pr3769 : Nat.Prime 3769 := by norm_num
theorem pr11161 : Nat.Prime 11161 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111611 : Nat.Prime 111611 := 
  lucas 2 [2, 5, 11161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr669667 : Nat.Prime 669667 := 
  lucas 2 [2, 3, 111611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr111611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr74651957 : Nat.Prime 74651957 := 
  lucas 2 [2, 2, 43, 71, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr71, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item565259002262623957 : Extra.Classified 565259002262623957 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 3769, 669667, 74651957] ⟨pr3, pr3769, pr669667, pr74651957, trivial⟩ (by decide +kernel)⟩
theorem pr33601 : Nat.Prime 33601 := 
  lucas 29 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1008031 : Nat.Prime 1008031 := 
  lucas 6 [2, 3, 5, 33601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr33601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr107981 : Nat.Prime 107981 := 
  lucas 2 [2, 2, 5, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr80235066089 : Nat.Prime 80235066089 := 
  lucas 3 [2, 2, 2, 293, 317, 107981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr293, pr317, pr107981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item566156037333325441 : Extra.Classified 566156037333325441 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 1008031, 80235066089] ⟨pr7, pr1008031, pr80235066089, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1257163 : Nat.Prime 1257163 := 
  lucas 2 [2, 3, 191, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr191, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr59387 : Nat.Prime 59387 := 
  lucas 2 [2, 23, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr8196237419 : Nat.Prime 8196237419 := 
  lucas 2 [2, 151, 457, 59387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr457, pr59387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item566720353231028383 : Extra.Classified 566720353231028383 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 11, 1257163, 8196237419] ⟨pr5, pr11, pr1257163, pr8196237419, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr52395313 : Nat.Prime 52395313 := 
  lucas 7 [2, 2, 2, 2, 3, 19, 73, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr73, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5309 : Nat.Prime 5309 := by norm_num
theorem pr66760012012081 : Nat.Prime 66760012012081 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 5309, 52395313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5309, pr52395313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item568595022306893941 : Extra.Classified 568595022306893941 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 17, 167, 66760012012081] ⟨pr3, pr17, pr167, pr66760012012081, trivial⟩ (by decide +kernel)⟩
theorem pr14081 : Nat.Prime 14081 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr591403 : Nat.Prime 591403 := 
  lucas 2 [2, 3, 7, 14081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr14081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr190552267 : Nat.Prime 190552267 := 
  lucas 3 [2, 3, 3, 79, 103, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr79, pr103, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr320890017629 : Nat.Prime 320890017629 := 
  lucas 2 [2, 2, 421, 190552267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr421, pr190552267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item569325957287532509 : Extra.Classified 569325957287532509 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 591403, 320890017629] ⟨pr3, pr591403, pr320890017629, trivial⟩ (by decide +kernel)⟩
theorem pr4663 : Nat.Prime 4663 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr47791 : Nat.Prime 47791 := 
  lucas 7 [2, 3, 3, 3, 3, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr573493 : Nat.Prime 573493 := 
  lucas 2 [2, 2, 3, 47791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr394327 : Nat.Prime 394327 := 
  lucas 3 [2, 3, 3, 19, 1153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr1153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40705879357981 : Nat.Prime 40705879357981 := 
  lucas 6 [2, 2, 3, 3, 5, 394327, 573493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr394327, pr573493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item569434546338796273 : Extra.Classified 569434546338796273 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 4663, 40705879357981] ⟨pr3, pr4663, pr40705879357981, trivial⟩ (by decide +kernel)⟩
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr23115821 : Nat.Prime 23115821 := 
  lucas 3 [2, 2, 5, 7, 13, 13, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr13, pr13, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82657 : Nat.Prime 82657 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr826571 : Nat.Prime 826571 := 
  lucas 2 [2, 5, 82657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr82657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr795161303 : Nat.Prime 795161303 := 
  lucas 5 [2, 13, 37, 826571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr826571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item569804996734517657 : Extra.Classified 569804996734517657 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [31, 23115821, 795161303] ⟨pr31, pr23115821, pr795161303, trivial⟩ (by decide +kernel)⟩
theorem pr3947 : Nat.Prime 3947 := by norm_num
theorem pr2676067 : Nat.Prime 2676067 := 
  lucas 2 [2, 3, 113, 3947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr113, pr3947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr12043 : Nat.Prime 12043 := 
  lucas 2 [2, 3, 3, 3, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120431 : Nat.Prime 120431 := 
  lucas 11 [2, 5, 12043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr12043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr526607848249019 : Nat.Prime 526607848249019 := 
  lucas 2 [2, 19, 43, 120431, 2676067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr43, pr120431, pr2676067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item571369515350201999 : Extra.Classified 571369515350201999 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 31, 526607848249019] ⟨pr5, pr7, pr31, pr526607848249019, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr197957 : Nat.Prime 197957 := 
  lucas 2 [2, 2, 11, 11, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8710109 : Nat.Prime 8710109 := 
  lucas 2 [2, 2, 11, 197957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr197957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr96618107 : Nat.Prime 96618107 := 
  lucas 2 [2, 13, 17, 79, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr79, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item571415331230351273 : Extra.Classified 571415331230351273 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 97, 8710109, 96618107] ⟨pr7, pr97, pr8710109, pr96618107, trivial⟩ (by decide +kernel)⟩
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr211469 : Nat.Prime 211469 := 
  lucas 2 [2, 2, 29, 1823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr1823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6827 : Nat.Prime 6827 := by norm_num
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr11587 : Nat.Prime 11587 := 
  lucas 2 [2, 3, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46349 : Nat.Prime 46349 := 
  lucas 2 [2, 2, 11587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92699 : Nat.Prime 92699 := 
  lucas 2 [2, 46349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr46349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr386042204531 : Nat.Prime 386042204531 := 
  lucas 2 [2, 5, 61, 6827, 92699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr6827, pr92699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item571451712649778657 : Extra.Classified 571451712649778657 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 211469, 386042204531] ⟨pr7, pr211469, pr386042204531, trivial⟩ (by decide +kernel)⟩
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13901 : Nat.Prime 13901 := 
  lucas 2 [2, 2, 5, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr15228721 : Nat.Prime 15228721 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 13, 1627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr13, pr1627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item572799669073544533 : Extra.Classified 572799669073544533 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 113, 4789, 13901, 15228721] ⟨pr5, pr113, pr4789, pr13901, pr15228721, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [558871067285526683, 559162312766976179, 559934166883024291, 560274464820540233, 560683042775244391, 561070009322579873, 561593522832996739, 561952419014321183, 562527373197825373, 563901776839242983, 564216860596124423, 564548124831173617, 565022273643197057, 565259002262623957, 566156037333325441, 566720353231028383, 568595022306893941, 569325957287532509, 569434546338796273, 569804996734517657, 571369515350201999, 571415331230351273, 571451712649778657, 572799669073544533]
theorem checked : Safe Extra.Classified entries :=
  cons item558871067285526683 (
  cons item559162312766976179 (
  cons item559934166883024291 (
  cons item560274464820540233 (
  cons item560683042775244391 (
  cons item561070009322579873 (
  cons item561593522832996739 (
  cons item561952419014321183 (
  cons item562527373197825373 (
  cons item563901776839242983 (
  cons item564216860596124423 (
  cons item564548124831173617 (
  cons item565022273643197057 (
  cons item565259002262623957 (
  cons item566156037333325441 (
  cons item566720353231028383 (
  cons item568595022306893941 (
  cons item569325957287532509 (
  cons item569434546338796273 (
  cons item569804996734517657 (
  cons item571369515350201999 (
  cons item571415331230351273 (
  cons item571451712649778657 (
  cons item572799669073544533 (nil))))))))))))))))))))))))
end Sieve.Check15b24
