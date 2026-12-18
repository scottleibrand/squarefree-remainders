import Extra
namespace Sieve.Check15b83
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr669551 : Nat.Prime 669551 := 
  lucas 11 [2, 5, 5, 7, 1913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr1913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5356409 : Nat.Prime 5356409 := 
  lucas 3 [2, 2, 2, 669551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr669551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr64276909 : Nat.Prime 64276909 := 
  lucas 10 [2, 2, 3, 5356409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5356409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr104179 : Nat.Prime 104179 := 
  lucas 2 [2, 3, 97, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136891207 : Nat.Prime 136891207 := 
  lucas 3 [2, 3, 3, 73, 104179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr73, pr104179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1434227815803983573 : Extra.Classified 1434227815803983573 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [163, 64276909, 136891207] ⟨pr163, pr64276909, pr136891207, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr136511 : Nat.Prime 136511 := 
  lucas 7 [2, 5, 11, 17, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr17, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2392764809 : Nat.Prime 2392764809 := 
  lucas 3 [2, 2, 2, 7, 313, 136511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr313, pr136511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr3231328378432523 : Nat.Prime 3231328378432523 := 
  lucas 2 [2, 41, 43, 383, 2392764809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr43, pr383, pr2392764809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38775940541190277 : Nat.Prime 38775940541190277 := 
  lucas 2 [2, 2, 3, 3231328378432523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3231328378432523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1434709800024056633 : Extra.Classified 1434709800024056633 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [37, 38775940541190277] ⟨pr37, pr38775940541190277, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr128327 : Nat.Prime 128327 := 
  lucas 5 [2, 11, 19, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr366941 : Nat.Prime 366941 := 
  lucas 2 [2, 2, 5, 7, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2115781807 : Nat.Prime 2115781807 := 
  lucas 3 [2, 3, 31, 31, 366941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr31, pr366941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1434940560339309389 : Extra.Classified 1434940560339309389 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 7, 151, 128327, 2115781807] ⟨pr5, pr7, pr151, pr128327, pr2115781807, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr2640823 : Nat.Prime 2640823 := 
  lucas 3 [2, 3, 233, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr233, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr70929431 : Nat.Prime 70929431 := 
  lucas 11 [2, 5, 11, 13, 193, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr13, pr193, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1435747037718534241 : Extra.Classified 1435747037718534241 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7, 73, 2640823, 70929431] ⟨pr3, pr5, pr7, pr73, pr2640823, pr70929431, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr449129 : Nat.Prime 449129 := 
  lucas 3 [2, 2, 2, 31, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr898259 : Nat.Prime 898259 := 
  lucas 2 [2, 449129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr449129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr21787 : Nat.Prime 21787 := 
  lucas 23 [2, 3, 3631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87149 : Nat.Prime 87149 := 
  lucas 2 [2, 2, 21787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr3709410037 : Nat.Prime 3709410037 := 
  lucas 2 [2, 2, 3, 3547, 87149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3547, pr87149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1436096719633426337 : Extra.Classified 1436096719633426337 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [431, 898259, 3709410037] ⟨pr431, pr898259, pr3709410037, trivial⟩ (by decide +kernel)⟩
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr578701 : Nat.Prime 578701 := 
  lucas 11 [2, 2, 3, 3, 5, 5, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr639143 : Nat.Prime 639143 := 
  lucas 5 [2, 7, 71, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr71, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287614351 : Nat.Prime 287614351 := 
  lucas 6 [2, 3, 3, 5, 5, 639143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr639143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1664427125380511 : Nat.Prime 1664427125380511 := 
  lucas 7 [2, 5, 578701, 287614351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr578701, pr287614351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1436400609203381249 : Extra.Classified 1436400609203381249 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [863, 1664427125380511] ⟨pr863, pr1664427125380511, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr459691 : Nat.Prime 459691 := 
  lucas 3 [2, 3, 5, 7, 11, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2683 : Nat.Prime 2683 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr912386347 : Nat.Prime 912386347 := 
  lucas 2 [2, 3, 19, 19, 157, 2683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr19, pr157, pr2683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr3125835624823 : Nat.Prime 3125835624823 := 
  lucas 5 [2, 3, 571, 912386347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr571, pr912386347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1436918504210509709 : Extra.Classified 1436918504210509709 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [459691, 3125835624823] ⟨pr459691, pr3125835624823, trivial⟩ (by decide +kernel)⟩
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr41017 : Nat.Prime 41017 := 
  lucas 5 [2, 2, 2, 3, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4339 : Nat.Prime 4339 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr255007 : Nat.Prime 255007 := 
  lucas 3 [2, 3, 3, 31, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14790407 : Nat.Prime 14790407 := 
  lucas 5 [2, 29, 255007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr255007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1668564975299 : Nat.Prime 1668564975299 := 
  lucas 2 [2, 13, 4339, 14790407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr4339, pr14790407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1437230121428624839 : Extra.Classified 1437230121428624839 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 41017, 1668564975299] ⟨pr3, pr7, pr41017, pr1668564975299, trivial⟩ (by decide +kernel)⟩
theorem pr7907 : Nat.Prime 7907 := by norm_num
theorem pr142327 : Nat.Prime 142327 := 
  lucas 3 [2, 3, 3, 7907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr19861 : Nat.Prime 19861 := 
  lucas 11 [2, 2, 3, 5, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4409143 : Nat.Prime 4409143 := 
  lucas 3 [2, 3, 37, 19861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr19861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr282185153 : Nat.Prime 282185153 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 4409143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr4409143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14109257651 : Nat.Prime 14109257651 := 
  lucas 2 [2, 5, 5, 282185153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr282185153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10102228478117 : Nat.Prime 10102228478117 := 
  lucas 2 [2, 2, 179, 14109257651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr179, pr14109257651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1437819872604958291 : Extra.Classified 1437819872604958291 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [142327, 10102228478117] ⟨pr142327, pr10102228478117, trivial⟩ (by decide +kernel)⟩
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3853 : Nat.Prime 3853 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr241453 : Nat.Prime 241453 := 
  lucas 2 [2, 2, 3, 3, 19, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2633861660456261 : Nat.Prime 2633861660456261 := 
  lucas 3 [2, 2, 5, 13, 3853, 10889, 241453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr3853, pr10889, pr241453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5267723320912523 : Nat.Prime 5267723320912523 := 
  lucas 2 [2, 2633861660456261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2633861660456261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1438088466609119803 : Extra.Classified 1438088466609119803 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 13, 5267723320912523] ⟨pr3, pr7, pr13, pr5267723320912523, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr15619 : Nat.Prime 15619 := 
  lucas 7 [2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3186277 : Nat.Prime 3186277 := 
  lucas 2 [2, 2, 3, 17, 15619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr15619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6871 : Nat.Prime 6871 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr41106476726267473 : Nat.Prime 41106476726267473 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 13, 17, 59, 6871, 3186277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr17, pr59, pr6871, pr3186277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1438726685419361587 : Extra.Classified 1438726685419361587 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 7, 41106476726267473] ⟨pr5, pr7, pr41106476726267473, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2895421 : Nat.Prime 2895421 := 
  lucas 2 [2, 2, 3, 5, 11, 41, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr41, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67733353634987 : Nat.Prime 67733353634987 := 
  lucas 2 [2, 13, 229, 3929, 2895421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr229, pr3929, pr2895421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1438859631268030889 : Extra.Classified 1438859631268030889 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 73, 97, 67733353634987] ⟨pr3, pr73, pr97, pr67733353634987, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr635431 : Nat.Prime 635431 := 
  lucas 3 [2, 3, 5, 59, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr452426873 : Nat.Prime 452426873 := 
  lucas 3 [2, 2, 2, 89, 635431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr635431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr844228545019 : Nat.Prime 844228545019 := 
  lucas 14 [2, 3, 311, 452426873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr311, pr452426873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5995711126724939 : Nat.Prime 5995711126724939 := 
  lucas 2 [2, 53, 67, 844228545019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr67, pr844228545019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11991422253449879 : Nat.Prime 11991422253449879 := 
  lucas 7 [2, 5995711126724939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5995711126724939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95931378027599033 : Nat.Prime 95931378027599033 := 
  lucas 3 [2, 2, 2, 11991422253449879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11991422253449879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1438970670413986007 : Extra.Classified 1438970670413986007 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 95931378027599033] ⟨pr3, pr5, pr95931378027599033, trivial⟩ (by decide +kernel)⟩
theorem pr47501 : Nat.Prime 47501 := 
  lucas 3 [2, 2, 5, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr37699 : Nat.Prime 37699 := 
  lucas 3 [2, 3, 61, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150797 : Nat.Prime 150797 := 
  lucas 2 [2, 2, 37699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117445227511 : Nat.Prime 117445227511 := 
  lucas 3 [2, 3, 5, 13, 1997, 150797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr1997, pr150797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30300868697839 : Nat.Prime 30300868697839 := 
  lucas 3 [2, 3, 43, 117445227511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr117445227511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1439321564016050467 : Extra.Classified 1439321564016050467 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [47501, 30300868697839] ⟨pr47501, pr30300868697839, trivial⟩ (by decide +kernel)⟩
theorem pr36187 : Nat.Prime 36187 := 
  lucas 3 [2, 3, 37, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr36919 : Nat.Prime 36919 := 
  lucas 3 [2, 3, 3, 7, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr153967999 : Nat.Prime 153967999 := 
  lucas 3 [2, 3, 79, 137, 2371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr137, pr2371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1439895634903013033 : Extra.Classified 1439895634903013033 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 36187, 36919, 153967999] ⟨pr7, pr36187, pr36919, pr153967999, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr29921 : Nat.Prime 29921 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr46381 : Nat.Prime 46381 := 
  lucas 7 [2, 2, 3, 5, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr556573 : Nat.Prime 556573 := 
  lucas 6 [2, 2, 3, 46381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr46381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1439981464974858283 : Extra.Classified 1439981464974858283 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 1327, 3833, 29921, 556573] ⟨pr17, pr1327, pr3833, pr29921, pr556573, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr8131961 : Nat.Prime 8131961 := 
  lucas 6 [2, 2, 2, 5, 263, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr263, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr3207913 : Nat.Prime 3207913 := 
  lucas 10 [2, 2, 2, 3, 73, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr73, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1475639981 : Nat.Prime 1475639981 := 
  lucas 10 [2, 2, 5, 23, 3207913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr3207913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11805119849 : Nat.Prime 11805119849 := 
  lucas 3 [2, 2, 2, 1475639981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1475639981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1439981613185910383 : Extra.Classified 1439981613185910383 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 8131961, 11805119849] ⟨pr3, pr5, pr8131961, pr11805119849, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr97553 : Nat.Prime 97553 := 
  lucas 3 [2, 2, 2, 2, 7, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr9225724954837 : Nat.Prime 9225724954837 := 
  lucas 2 [2, 2, 3, 13, 271, 2237, 97553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr271, pr2237, pr97553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1440550823073039749 : Extra.Classified 1440550823073039749 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 11, 17, 167, 9225724954837] ⟨pr5, pr11, pr17, pr167, pr9225724954837, trivial⟩ (by decide +kernel)⟩
theorem pr113051 : Nat.Prime 113051 := 
  lucas 6 [2, 5, 5, 7, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1357516409 : Nat.Prime 1357516409 := 
  lucas 3 [2, 2, 2, 19, 79, 113051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr79, pr113051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32580393817 : Nat.Prime 32580393817 := 
  lucas 7 [2, 2, 2, 3, 1357516409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1357516409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr15491977259983501 : Nat.Prime 15491977259983501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 317, 32580393817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr317, pr32580393817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1440753885178465657 : Extra.Classified 1440753885178465657 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 15491977259983501] ⟨pr3, pr31, pr15491977259983501, trivial⟩ (by decide +kernel)⟩
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr29179 : Nat.Prime 29179 := 
  lucas 13 [2, 3, 3, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr706921 : Nat.Prime 706921 := 
  lucas 7 [2, 2, 2, 3, 5, 43, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr43, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13976689 : Nat.Prime 13976689 := 
  lucas 14 [2, 2, 2, 2, 3, 11, 103, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr103, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1441503141255794767 : Extra.Classified 1441503141255794767 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 29179, 706921, 13976689] ⟨pr5, pr29179, pr706921, pr13976689, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr4003 : Nat.Prime 4003 := by norm_num
theorem pr40031 : Nat.Prime 40031 := 
  lucas 19 [2, 5, 4003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8726759 : Nat.Prime 8726759 := 
  lucas 13 [2, 109, 40031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr40031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr998237 : Nat.Prime 998237 := 
  lucas 2 [2, 2, 479, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr479, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr784023635149471 : Nat.Prime 784023635149471 := 
  lucas 3 [2, 3, 3, 5, 998237, 8726759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr998237, pr8726759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1441819465039877233 : Extra.Classified 1441819465039877233 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 613, 784023635149471] ⟨pr3, pr613, pr784023635149471, trivial⟩ (by decide +kernel)⟩
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr5142289 : Nat.Prime 5142289 := 
  lucas 7 [2, 2, 2, 2, 3, 149, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr149, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr518431 : Nat.Prime 518431 := 
  lucas 19 [2, 3, 5, 11, 1571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr1571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138627945485069 : Nat.Prime 138627945485069 := 
  lucas 2 [2, 2, 13, 518431, 5142289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr518431, pr5142289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1442701028663115131 : Extra.Classified 1442701028663115131 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 3469, 138627945485069] ⟨pr3, pr3469, pr138627945485069, trivial⟩ (by decide +kernel)⟩
theorem pr3433 : Nat.Prime 3433 := by norm_num
theorem pr75527 : Nat.Prime 75527 := 
  lucas 5 [2, 11, 3433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr3433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1342111 : Nat.Prime 1342111 := 
  lucas 6 [2, 3, 5, 7, 7, 11, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr11, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83449777759 : Nat.Prime 83449777759 := 
  lucas 3 [2, 3, 43, 241, 1342111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr241, pr1342111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1443320902540114399 : Extra.Classified 1443320902540114399 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [229, 75527, 83449777759] ⟨pr229, pr75527, pr83449777759, trivial⟩ (by decide +kernel)⟩
theorem pr34471 : Nat.Prime 34471 := 
  lucas 6 [2, 3, 3, 5, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr206827 : Nat.Prime 206827 := 
  lucas 2 [2, 3, 34471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr34471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr10445401 : Nat.Prime 10445401 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33409 : Nat.Prime 33409 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3489704020091 : Nat.Prime 3489704020091 := 
  lucas 2 [2, 5, 33409, 10445401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr33409, pr10445401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6979408040183 : Nat.Prime 6979408040183 := 
  lucas 5 [2, 3489704020091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3489704020091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1443530026726929373 : Extra.Classified 1443530026726929373 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [206827, 6979408040183] ⟨pr206827, pr6979408040183, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1434227815803983573, 1434709800024056633, 1434940560339309389, 1435747037718534241, 1436096719633426337, 1436400609203381249, 1436918504210509709, 1437230121428624839, 1437819872604958291, 1438088466609119803, 1438726685419361587, 1438859631268030889, 1438970670413986007, 1439321564016050467, 1439895634903013033, 1439981464974858283, 1439981613185910383, 1440550823073039749, 1440753885178465657, 1441503141255794767, 1441819465039877233, 1442701028663115131, 1443320902540114399, 1443530026726929373]
theorem checked : Safe Extra.Classified entries :=
  cons item1434227815803983573 (
  cons item1434709800024056633 (
  cons item1434940560339309389 (
  cons item1435747037718534241 (
  cons item1436096719633426337 (
  cons item1436400609203381249 (
  cons item1436918504210509709 (
  cons item1437230121428624839 (
  cons item1437819872604958291 (
  cons item1438088466609119803 (
  cons item1438726685419361587 (
  cons item1438859631268030889 (
  cons item1438970670413986007 (
  cons item1439321564016050467 (
  cons item1439895634903013033 (
  cons item1439981464974858283 (
  cons item1439981613185910383 (
  cons item1440550823073039749 (
  cons item1440753885178465657 (
  cons item1441503141255794767 (
  cons item1441819465039877233 (
  cons item1442701028663115131 (
  cons item1443320902540114399 (
  cons item1443530026726929373 (nil))))))))))))))))))))))))
end Sieve.Check15b83
