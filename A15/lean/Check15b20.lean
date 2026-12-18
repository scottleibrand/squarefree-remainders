import Extra
namespace Sieve.Check15b20
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr127277 : Nat.Prime 127277 := 
  lucas 2 [2, 2, 47, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr30187 : Nat.Prime 30187 := 
  lucas 5 [2, 3, 3, 3, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr91647733 : Nat.Prime 91647733 := 
  lucas 13 [2, 2, 3, 11, 23, 30187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr23, pr30187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr549886399 : Nat.Prime 549886399 := 
  lucas 15 [2, 3, 91647733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr91647733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399757824110461 : Nat.Prime 1399757824110461 := 
  lucas 2 [2, 2, 5, 127277, 549886399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr127277, pr549886399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item496914027559213657 : Extra.Classified 496914027559213657 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 71, 1399757824110461] ⟨pr5, pr71, pr1399757824110461, trivial⟩ (by decide +kernel)⟩
theorem pr6373 : Nat.Prime 6373 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr2525201066441 : Nat.Prime 2525201066441 := 
  lucas 6 [2, 2, 2, 5, 13, 619, 1231, 6373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr619, pr1231, pr6373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr166304691833671379 : Nat.Prime 166304691833671379 := 
  lucas 2 [2, 13, 17, 149, 2525201066441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr149, pr2525201066441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item498914075501014153 : Extra.Classified 498914075501014153 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 166304691833671379] ⟨pr3, pr166304691833671379, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr3919 : Nat.Prime 3919 := by norm_num
theorem pr399739 : Nat.Prime 399739 := 
  lucas 2 [2, 3, 17, 3919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr3919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11551 : Nat.Prime 11551 := 
  lucas 7 [2, 3, 5, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr15455239 : Nat.Prime 15455239 := 
  lucas 6 [2, 3, 223, 11551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr223, pr11551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item498934091502689341 : Extra.Classified 498934091502689341 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 83, 139, 399739, 15455239] ⟨pr7, pr83, pr139, pr399739, pr15455239, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr1193513 : Nat.Prime 1193513 := 
  lucas 3 [2, 2, 2, 193, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr193, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr757553 : Nat.Prime 757553 := 
  lucas 3 [2, 2, 2, 2, 113, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr113, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19696379 : Nat.Prime 19696379 := 
  lucas 2 [2, 13, 757553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr757553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157571033 : Nat.Prime 157571033 := 
  lucas 3 [2, 2, 2, 19696379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19696379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr945426199 : Nat.Prime 945426199 := 
  lucas 6 [2, 3, 157571033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157571033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item499871657357859557 : Extra.Classified 499871657357859557 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [443, 1193513, 945426199] ⟨pr443, pr1193513, pr945426199, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1545391 : Nat.Prime 1545391 := 
  lucas 3 [2, 3, 3, 5, 7, 11, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7477 : Nat.Prime 7477 := by norm_num
theorem pr394761210953149 : Nat.Prime 394761210953149 := 
  lucas 2 [2, 2, 3, 3, 13, 73, 7477, 1545391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr73, pr7477, pr1545391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item500162454277639787 : Extra.Classified 500162454277639787 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 181, 394761210953149] ⟨pr7, pr181, pr394761210953149, trivial⟩ (by decide +kernel)⟩
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr2284963 : Nat.Prime 2284963 := 
  lucas 2 [2, 3, 229, 1663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr229, pr1663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr4139323 : Nat.Prime 4139323 := 
  lucas 2 [2, 3, 11, 59, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr59, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66229169 : Nat.Prime 66229169 := 
  lucas 3 [2, 2, 2, 2, 4139323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr4139323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item500452280667765841 : Extra.Classified 500452280667765841 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3307, 2284963, 66229169] ⟨pr3307, pr2284963, pr66229169, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr17761 : Nat.Prime 17761 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1882667 : Nat.Prime 1882667 := 
  lucas 2 [2, 53, 17761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr17761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11296003 : Nat.Prime 11296003 := 
  lucas 5 [2, 3, 1882667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1882667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item500708815217718671 : Extra.Classified 500708815217718671 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 31, 281, 293, 827, 11296003] ⟨pr3, pr7, pr31, pr281, pr293, pr827, pr11296003, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr41189 : Nat.Prime 41189 := 
  lucas 2 [2, 2, 7, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547154677 : Nat.Prime 547154677 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 41, 41189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr41, pr41189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31189 : Nat.Prime 31189 := 
  lucas 13 [2, 2, 3, 23, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3118901 : Nat.Prime 3118901 := 
  lucas 2 [2, 2, 5, 5, 31189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr31189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23891297769499679 : Nat.Prime 23891297769499679 := 
  lucas 7 [2, 7, 3118901, 547154677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3118901, pr547154677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item501717253159494283 : Extra.Classified 501717253159494283 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 23891297769499679] ⟨pr3, pr7, pr23891297769499679, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr76003 : Nat.Prime 76003 := 
  lucas 5 [2, 3, 53, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6840271 : Nat.Prime 6840271 := 
  lucas 6 [2, 3, 3, 5, 76003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr76003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr15746303843 : Nat.Prime 15746303843 := 
  lucas 2 [2, 1151, 6840271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1151, pr6840271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item501858275693263483 : Extra.Classified 501858275693263483 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 53, 271, 317, 15746303843] ⟨pr7, pr53, pr271, pr317, pr15746303843, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr13229 : Nat.Prime 13229 := 
  lucas 2 [2, 2, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr22877 : Nat.Prime 22877 := 
  lucas 2 [2, 2, 7, 19, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249980502059 : Nat.Prime 249980502059 := 
  lucas 2 [2, 7, 59, 13229, 22877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr13229, pr22877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item502957020435177179 : Extra.Classified 502957020435177179 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 349, 1153, 249980502059] ⟨pr5, pr349, pr1153, pr249980502059, trivial⟩ (by decide +kernel)⟩
theorem pr17929 : Nat.Prime 17929 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11621 : Nat.Prime 11621 := 
  lucas 2 [2, 2, 5, 7, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr209179 : Nat.Prime 209179 := 
  lucas 10 [2, 3, 3, 11621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr713497 : Nat.Prime 713497 := 
  lucas 10 [2, 2, 2, 3, 7, 31, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr31, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2853989 : Nat.Prime 2853989 := 
  lucas 2 [2, 2, 713497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr713497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item503065231152733937 : Extra.Classified 503065231152733937 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [47, 17929, 209179, 2853989] ⟨pr47, pr17929, pr209179, pr2853989, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr19401091 : Nat.Prime 19401091 := 
  lucas 12 [2, 3, 5, 19, 101, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr101, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4091 : Nat.Prime 4091 := by norm_num
theorem pr392737 : Nat.Prime 392737 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 4091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr4091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2356423 : Nat.Prime 2356423 := 
  lucas 3 [2, 3, 392737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr392737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274303062344959 : Nat.Prime 274303062344959 := 
  lucas 3 [2, 3, 2356423, 19401091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2356423, pr19401091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item503894725527689687 : Extra.Classified 503894725527689687 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 167, 274303062344959] ⟨pr11, pr167, pr274303062344959, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1926031 : Nat.Prime 1926031 := 
  lucas 7 [2, 3, 5, 19, 31, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr31, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr7972763 : Nat.Prime 7972763 := 
  lucas 2 [2, 7, 17, 139, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr139, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr262064719811 : Nat.Prime 262064719811 := 
  lucas 6 [2, 5, 19, 173, 7972763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr173, pr7972763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item504744774362302189 : Extra.Classified 504744774362302189 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1926031, 262064719811] ⟨pr1926031, pr262064719811, trivial⟩ (by decide +kernel)⟩
theorem pr8377 : Nat.Prime 8377 := by norm_num
theorem pr18149 : Nat.Prime 18149 := 
  lucas 2 [2, 2, 13, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36299 : Nat.Prime 36299 := 
  lucas 2 [2, 18149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr18149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr332921432959 : Nat.Prime 332921432959 := 
  lucas 6 [2, 3, 19, 43, 1871, 36299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr43, pr1871, pr36299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item504787794745456307 : Extra.Classified 504787794745456307 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [181, 8377, 332921432959] ⟨pr181, pr8377, pr332921432959, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr11261 : Nat.Prime 11261 := 
  lucas 2 [2, 2, 5, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr242291677 : Nat.Prime 242291677 := 
  lucas 2 [2, 2, 3, 11, 163, 11261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr163, pr11261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr404078552233273 : Nat.Prime 404078552233273 := 
  lucas 10 [2, 2, 2, 3, 3, 3, 7, 1103, 242291677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr1103, pr242291677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item506310425948291071 : Extra.Classified 506310425948291071 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 179, 404078552233273] ⟨pr7, pr179, pr404078552233273, trivial⟩ (by decide +kernel)⟩
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr2879 : Nat.Prime 2879 := by norm_num
theorem pr1716920441 : Nat.Prime 1716920441 := 
  lucas 6 [2, 2, 2, 5, 17, 877, 2879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr877, pr2879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item506521134954164227 : Extra.Classified 506521134954164227 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 37, 1201, 2213, 1716920441] ⟨pr3, pr37, pr1201, pr2213, pr1716920441, trivial⟩ (by decide +kernel)⟩
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr47881 : Nat.Prime 47881 := 
  lucas 29 [2, 2, 2, 3, 3, 5, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1159381 : Nat.Prime 1159381 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 19, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr19, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr50294163424867 : Nat.Prime 50294163424867 := 
  lucas 2 [2, 3, 151, 47881, 1159381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr151, pr47881, pr1159381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item507216638139783727 : Extra.Classified 507216638139783727 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 2017, 50294163424867] ⟨pr5, pr2017, pr50294163424867, trivial⟩ (by decide +kernel)⟩
theorem pr9413 : Nat.Prime 9413 := by norm_num
theorem pr1472813 : Nat.Prime 1472813 := 
  lucas 2 [2, 2, 11, 11, 17, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr17, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr917869 : Nat.Prime 917869 := 
  lucas 6 [2, 2, 3, 7, 7, 7, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr7, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr508998334392530441 : Nat.Prime 508998334392530441 := 
  lucas 6 [2, 2, 2, 5, 9413, 917869, 1472813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr9413, pr917869, pr1472813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item508998334392530473 : Extra.Classified 508998334392530473 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [508998334392530441] ⟨pr508998334392530441, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr54851 : Nat.Prime 54851 := 
  lucas 6 [2, 5, 5, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr56299 : Nat.Prime 56299 := 
  lucas 10 [2, 3, 11, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106778815893523 : Nat.Prime 106778815893523 := 
  lucas 2 [2, 3, 3, 17, 113, 54851, 56299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr113, pr54851, pr56299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item509655288259785287 : Extra.Classified 509655288259785287 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 37, 43, 106778815893523] ⟨pr3, pr37, pr43, pr106778815893523, trivial⟩ (by decide +kernel)⟩
theorem pr4817 : Nat.Prime 4817 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr481867 : Nat.Prime 481867 := 
  lucas 2 [2, 3, 7, 7, 11, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr11, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3871319479 : Nat.Prime 3871319479 := 
  lucas 3 [2, 3, 13, 103, 481867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr103, pr481867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1138167926827 : Nat.Prime 1138167926827 := 
  lucas 3 [2, 3, 7, 7, 3871319479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr3871319479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item509877606027886303 : Extra.Classified 509877606027886303 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 4817, 1138167926827] ⟨pr3, pr31, pr4817, pr1138167926827, trivial⟩ (by decide +kernel)⟩
theorem pr26407 : Nat.Prime 26407 := 
  lucas 5 [2, 3, 3, 3, 3, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52543 : Nat.Prime 52543 := 
  lucas 3 [2, 3, 3, 3, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr525431 : Nat.Prime 525431 := 
  lucas 7 [2, 5, 52543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr52543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3119 : Nat.Prime 3119 := by norm_num
theorem pr7360841 : Nat.Prime 7360841 := 
  lucas 3 [2, 2, 2, 5, 59, 3119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr59, pr3119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item510660420757841677 : Extra.Classified 510660420757841677 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 26407, 525431, 7360841] ⟨pr5, pr26407, pr525431, pr7360841, trivial⟩ (by decide +kernel)⟩
theorem pr66221 : Nat.Prime 66221 := 
  lucas 2 [2, 2, 5, 7, 11, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5297681 : Nat.Prime 5297681 := 
  lucas 6 [2, 2, 2, 2, 5, 66221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr66221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31786087 : Nat.Prime 31786087 := 
  lucas 5 [2, 3, 5297681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5297681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2097881743 : Nat.Prime 2097881743 := 
  lucas 5 [2, 3, 11, 31786087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31786087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50349161833 : Nat.Prime 50349161833 := 
  lucas 7 [2, 2, 2, 3, 2097881743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2097881743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr275510613550177 : Nat.Prime 275510613550177 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 19, 50349161833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr50349161833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1653063681301063 : Nat.Prime 1653063681301063 := 
  lucas 3 [2, 3, 275510613550177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr275510613550177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item510796677522028979 : Extra.Classified 510796677522028979 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 103, 1653063681301063] ⟨pr3, pr103, pr1653063681301063, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr11987 : Nat.Prime 11987 := 
  lucas 2 [2, 13, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr10589 : Nat.Prime 10589 := 
  lucas 2 [2, 2, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr114998890759 : Nat.Prime 114998890759 := 
  lucas 3 [2, 3, 151, 10589, 11987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr151, pr10589, pr11987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr102349932766636073 : Nat.Prime 102349932766636073 := 
  lucas 3 [2, 2, 2, 7, 23, 691, 114998890759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr23, pr691, pr114998890759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item511749663833180621 : Extra.Classified 511749663833180621 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 102349932766636073] ⟨pr5, pr102349932766636073, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr12143 : Nat.Prime 12143 := 
  lucas 10 [2, 13, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5939 : Nat.Prime 5939 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr26237 : Nat.Prime 26237 := 
  lucas 2 [2, 2, 7, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16522175182739069 : Nat.Prime 16522175182739069 := 
  lucas 2 [2, 2, 37, 59, 5939, 12143, 26237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr59, pr5939, pr12143, pr26237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item512187430664913187 : Extra.Classified 512187430664913187 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 16522175182739069] ⟨pr31, pr16522175182739069, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [496914027559213657, 498914075501014153, 498934091502689341, 499871657357859557, 500162454277639787, 500452280667765841, 500708815217718671, 501717253159494283, 501858275693263483, 502957020435177179, 503065231152733937, 503894725527689687, 504744774362302189, 504787794745456307, 506310425948291071, 506521134954164227, 507216638139783727, 508998334392530473, 509655288259785287, 509877606027886303, 510660420757841677, 510796677522028979, 511749663833180621, 512187430664913187]
theorem checked : Safe Extra.Classified entries :=
  cons item496914027559213657 (
  cons item498914075501014153 (
  cons item498934091502689341 (
  cons item499871657357859557 (
  cons item500162454277639787 (
  cons item500452280667765841 (
  cons item500708815217718671 (
  cons item501717253159494283 (
  cons item501858275693263483 (
  cons item502957020435177179 (
  cons item503065231152733937 (
  cons item503894725527689687 (
  cons item504744774362302189 (
  cons item504787794745456307 (
  cons item506310425948291071 (
  cons item506521134954164227 (
  cons item507216638139783727 (
  cons item508998334392530473 (
  cons item509655288259785287 (
  cons item509877606027886303 (
  cons item510660420757841677 (
  cons item510796677522028979 (
  cons item511749663833180621 (
  cons item512187430664913187 (nil))))))))))))))))))))))))
end Sieve.Check15b20
