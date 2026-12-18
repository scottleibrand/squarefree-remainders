import Extra
namespace Sieve.Check15b133
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr190159 : Nat.Prime 190159 := 
  lucas 3 [2, 3, 41, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11029223 : Nat.Prime 11029223 := 
  lucas 5 [2, 29, 190159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr190159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8536618603 : Nat.Prime 8536618603 := 
  lucas 2 [2, 3, 3, 43, 11029223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr11029223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr85878383146181 : Nat.Prime 85878383146181 := 
  lucas 2 [2, 2, 5, 503, 8536618603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr503, pr8536618603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2176759377606249823 : Extra.Classified 2176759377606249823 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 71, 85878383146181] ⟨pr3, pr7, pr17, pr71, pr85878383146181, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr167771 : Nat.Prime 167771 := 
  lucas 2 [2, 5, 19, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr947570609 : Nat.Prime 947570609 := 
  lucas 3 [2, 2, 2, 2, 353, 167771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr353, pr167771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr48845369752733 : Nat.Prime 48845369752733 := 
  lucas 2 [2, 2, 7, 7, 263, 947570609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr263, pr947570609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2179431552997197823 : Extra.Classified 2179431552997197823 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 107, 139, 48845369752733] ⟨pr3, pr107, pr139, pr48845369752733, trivial⟩ (by decide +kernel)⟩
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr406513 : Nat.Prime 406513 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr120277 : Nat.Prime 120277 := 
  lucas 2 [2, 2, 3, 3, 13, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr721663 : Nat.Prime 721663 := 
  lucas 5 [2, 3, 120277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr120277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4078839277 : Nat.Prime 4078839277 := 
  lucas 11 [2, 2, 3, 3, 157, 721663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr157, pr721663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2180403066179597879 : Extra.Classified 2180403066179597879 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 263, 406513, 4078839277] ⟨pr5, pr263, pr406513, pr4078839277, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr286479001 : Nat.Prime 286479001 := 
  lucas 19 [2, 2, 2, 3, 3, 5, 5, 5, 139, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr5, pr139, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183346560641 : Nat.Prime 183346560641 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 286479001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr286479001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2181209310610070791 : Extra.Classified 2181209310610070791 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 37, 61, 251, 183346560641] ⟨pr3, pr7, pr37, pr61, pr251, pr183346560641, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr19777 : Nat.Prime 19777 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr116269 : Nat.Prime 116269 := 
  lucas 6 [2, 2, 3, 9689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5684245376137 : Nat.Prime 5684245376137 := 
  lucas 5 [2, 2, 2, 3, 103, 19777, 116269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr103, pr19777, pr116269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2181664533569769929 : Extra.Classified 2181664533569769929 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 107, 211, 5684245376137] ⟨pr17, pr107, pr211, pr5684245376137, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr4297303 : Nat.Prime 4297303 := 
  lucas 5 [2, 3, 3, 181, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr181, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17189213 : Nat.Prime 17189213 := 
  lucas 2 [2, 2, 4297303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4297303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr2818609 : Nat.Prime 2818609 := 
  lucas 7 [2, 2, 2, 2, 3, 13, 4517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr4517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50734963 : Nat.Prime 50734963 := 
  lucas 2 [2, 3, 3, 2818609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2818609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304409779 : Nat.Prime 304409779 := 
  lucas 2 [2, 3, 50734963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr50734963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2181979409224308583 : Extra.Classified 2181979409224308583 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 139, 17189213, 304409779] ⟨pr3, pr139, pr17189213, pr304409779, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr145980303409 : Nat.Prime 145980303409 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 3, 61, 353, 5231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr61, pr353, pr5231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224809667249861 : Nat.Prime 224809667249861 := 
  lucas 2 [2, 2, 5, 7, 11, 145980303409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr145980303409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2182677059328900457 : Extra.Classified 2182677059328900457 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 19, 73, 224809667249861] ⟨pr7, pr19, pr73, pr224809667249861, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr23017 : Nat.Prime 23017 := 
  lucas 5 [2, 2, 2, 3, 7, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr107507 : Nat.Prime 107507 := 
  lucas 2 [2, 7, 7, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr207058483 : Nat.Prime 207058483 := 
  lucas 3 [2, 3, 3, 107, 107507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr107, pr107507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2484701797 : Nat.Prime 2484701797 := 
  lucas 5 [2, 2, 3, 207058483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr207058483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1724383047119 : Nat.Prime 1724383047119 := 
  lucas 13 [2, 347, 2484701797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr347, pr2484701797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2182956852754591267 : Extra.Classified 2182956852754591267 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 11, 23017, 1724383047119] ⟨pr5, pr11, pr23017, pr1724383047119, trivial⟩ (by decide +kernel)⟩
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr3603251 : Nat.Prime 3603251 := 
  lucas 2 [2, 5, 5, 5, 7, 29, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr29, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr324677677 : Nat.Prime 324677677 := 
  lucas 2 [2, 2, 3, 79, 239, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr239, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2184194271800240221 : Extra.Classified 2184194271800240221 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1867, 3603251, 324677677] ⟨pr1867, pr3603251, pr324677677, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr45120157 : Nat.Prime 45120157 := 
  lucas 5 [2, 2, 3, 1289, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1289, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr451201571 : Nat.Prime 451201571 := 
  lucas 2 [2, 5, 45120157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr45120157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54144188521 : Nat.Prime 54144188521 := 
  lucas 19 [2, 2, 2, 3, 5, 451201571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr451201571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr324865131127 : Nat.Prime 324865131127 := 
  lucas 3 [2, 3, 54144188521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr54144188521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr145624043678989021 : Nat.Prime 145624043678989021 := 
  lucas 10 [2, 2, 3, 5, 31, 241, 324865131127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr241, pr324865131127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2184360655184836339 : Extra.Classified 2184360655184836339 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 145624043678989021] ⟨pr3, pr5, pr145624043678989021, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr12161 : Nat.Prime 12161 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr1728253 : Nat.Prime 1728253 := 
  lucas 2 [2, 2, 3, 3, 61, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr61, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr306834037621 : Nat.Prime 306834037621 := 
  lucas 2 [2, 2, 3, 5, 11, 269, 1728253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr269, pr1728253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7462817463017963 : Nat.Prime 7462817463017963 := 
  lucas 2 [2, 12161, 306834037621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12161, pr306834037621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2186605516664263223 : Extra.Classified 2186605516664263223 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [293, 7462817463017963] ⟨pr293, pr7462817463017963, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr5503 : Nat.Prime 5503 := by norm_num
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr60133 : Nat.Prime 60133 := 
  lucas 6 [2, 2, 3, 5011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr17587699841 : Nat.Prime 17587699841 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 457, 60133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr457, pr60133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2187440321397745079 : Extra.Classified 2187440321397745079 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [97, 233, 5503, 17587699841] ⟨pr97, pr233, pr5503, pr17587699841, trivial⟩ (by decide +kernel)⟩
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr96157 : Nat.Prime 96157 := 
  lucas 5 [2, 2, 3, 3, 2671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr2671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr8951 : Nat.Prime 8951 := by norm_num
theorem pr6494577071 : Nat.Prime 6494577071 := 
  lucas 13 [2, 5, 37, 37, 53, 8951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr37, pr53, pr8951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77934924853 : Nat.Prime 77934924853 := 
  lucas 2 [2, 2, 3, 6494577071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6494577071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22756998057077 : Nat.Prime 22756998057077 := 
  lucas 2 [2, 2, 73, 77934924853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr77934924853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2188244662174353217 : Extra.Classified 2188244662174353217 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [96157, 22756998057077] ⟨pr96157, pr22756998057077, trivial⟩ (by decide +kernel)⟩
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr8273 : Nat.Prime 8273 := by norm_num
theorem pr49639 : Nat.Prime 49639 := 
  lucas 3 [2, 3, 8273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr60217 : Nat.Prime 60217 := 
  lucas 5 [2, 2, 2, 3, 13, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240869 : Nat.Prime 240869 := 
  lucas 2 [2, 2, 60217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr60217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2190515860546104809 : Extra.Classified 2190515860546104809 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 1741, 5011, 49639, 240869] ⟨pr3, pr7, pr1741, pr5011, pr49639, pr240869, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr18379 : Nat.Prime 18379 := 
  lucas 3 [2, 3, 3, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr3187169 : Nat.Prime 3187169 := 
  lucas 3 [2, 2, 2, 2, 2, 137, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr137, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6374339 : Nat.Prime 6374339 := 
  lucas 2 [2, 3187169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3187169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4787 : Nat.Prime 4787 := by norm_num
theorem pr5675596707499 : Nat.Prime 5675596707499 := 
  lucas 2 [2, 3, 31, 4787, 6374339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr4787, pr6374339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2190547629629608589 : Extra.Classified 2190547629629608589 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 18379, 5675596707499] ⟨pr3, pr7, pr18379, pr5675596707499, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr9133 : Nat.Prime 9133 := by norm_num
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr611641 : Nat.Prime 611641 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 1699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr1699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr483646031764741 : Nat.Prime 483646031764741 := 
  lucas 2 [2, 2, 3, 3, 5, 13, 37, 9133, 611641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr37, pr9133, pr611641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4836460317647411 : Nat.Prime 4836460317647411 := 
  lucas 2 [2, 5, 483646031764741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr483646031764741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2190916523894278207 : Extra.Classified 2190916523894278207 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 151, 4836460317647411] ⟨pr3, pr151, pr4836460317647411, trivial⟩ (by decide +kernel)⟩
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr47937833089 : Nat.Prime 47937833089 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 9907, 12601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr9907, pr12601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr29297 : Nat.Prime 29297 := 
  lucas 3 [2, 2, 2, 2, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7617221 : Nat.Prime 7617221 := 
  lucas 2 [2, 2, 5, 13, 29297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr29297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr730306137800051339 : Nat.Prime 730306137800051339 := 
  lucas 2 [2, 7617221, 47937833089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7617221, pr47937833089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2190918413400154033 : Extra.Classified 2190918413400154033 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 730306137800051339] ⟨pr3, pr730306137800051339, trivial⟩ (by decide +kernel)⟩
theorem pr2146519 : Nat.Prime 2146519 := 
  lucas 3 [2, 3, 3, 11, 37, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr37, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr102001 : Nat.Prime 102001 := 
  lucas 31 [2, 2, 2, 2, 3, 5, 5, 5, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1020796427711 : Nat.Prime 1020796427711 := 
  lucas 7 [2, 5, 47, 107, 199, 102001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr107, pr199, pr102001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2191158927213788137 : Extra.Classified 2191158927213788137 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [2146519, 1020796427711] ⟨pr2146519, pr1020796427711, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr1905599 : Nat.Prime 1905599 := 
  lucas 11 [2, 17, 41, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr41, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6869 : Nat.Prime 6869 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr194859793 : Nat.Prime 194859793 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 197, 6869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr197, pr6869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2191186622044626403 : Extra.Classified 2191186622044626403 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 281, 1905599, 194859793] ⟨pr3, pr7, pr281, pr1905599, pr194859793, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31189 : Nat.Prime 31189 := 
  lucas 13 [2, 2, 3, 23, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18463889 : Nat.Prime 18463889 := 
  lucas 3 [2, 2, 2, 2, 37, 31189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr31189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68351 : Nat.Prime 68351 := 
  lucas 17 [2, 5, 5, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr820213 : Nat.Prime 820213 := 
  lucas 2 [2, 2, 3, 68351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr68351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr438246383911474867 : Nat.Prime 438246383911474867 := 
  lucas 5 [2, 3, 7, 13, 53, 820213, 18463889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr53, pr820213, pr18463889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2191231919557376383 : Extra.Classified 2191231919557376383 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 438246383911474867] ⟨pr5, pr438246383911474867, trivial⟩ (by decide +kernel)⟩
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr14173 : Nat.Prime 14173 := 
  lucas 2 [2, 2, 3, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141731 : Nat.Prime 141731 := 
  lucas 2 [2, 5, 14173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr14173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr661481 : Nat.Prime 661481 := 
  lucas 3 [2, 2, 2, 5, 23, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80621 : Nat.Prime 80621 := 
  lucas 2 [2, 2, 5, 29, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2191938698937904991 : Nat.Prime 2191938698937904991 := 
  lucas 7 [2, 5, 29, 80621, 141731, 661481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr80621, pr141731, pr661481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2191938698937907039 : Extra.Classified 2191938698937907039 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2191938698937904991] ⟨pr2191938698937904991, trivial⟩ (by decide +kernel)⟩
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr7107949 : Nat.Prime 7107949 := 
  lucas 2 [2, 2, 3, 3, 347, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr347, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr618031 : Nat.Prime 618031 := 
  lucas 13 [2, 3, 3, 3, 3, 5, 7, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10635077449 : Nat.Prime 10635077449 := 
  lucas 7 [2, 2, 2, 3, 3, 239, 618031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr239, pr618031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2192214055437721057 : Extra.Classified 2192214055437721057 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [29, 7107949, 10635077449] ⟨pr29, pr7107949, pr10635077449, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr16421 : Nat.Prime 16421 := 
  lucas 2 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32843 : Nat.Prime 32843 := 
  lucas 2 [2, 16421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr115935791 : Nat.Prime 115935791 := 
  lucas 17 [2, 5, 353, 32843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr353, pr32843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr695614747 : Nat.Prime 695614747 := 
  lucas 2 [2, 3, 115935791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr115935791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2782458989 : Nat.Prime 2782458989 := 
  lucas 2 [2, 2, 695614747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr695614747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5564917979 : Nat.Prime 5564917979 := 
  lucas 2 [2, 2782458989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2782458989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233726555119 : Nat.Prime 233726555119 := 
  lucas 3 [2, 3, 7, 5564917979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5564917979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44408045472611 : Nat.Prime 44408045472611 := 
  lucas 2 [2, 5, 19, 233726555119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr233726555119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199303308081078169 : Nat.Prime 199303308081078169 := 
  lucas 14 [2, 2, 2, 3, 11, 17, 44408045472611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr17, pr44408045472611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2192336388891861907 : Extra.Classified 2192336388891861907 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 199303308081078169] ⟨pr11, pr199303308081078169, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr153421 : Nat.Prime 153421 := 
  lucas 2 [2, 2, 3, 5, 2557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr2557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1942927608429133 : Nat.Prime 1942927608429133 := 
  lucas 11 [2, 2, 3, 13, 13, 13, 43, 11171, 153421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr13, pr43, pr11171, pr153421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2193565269916491221 : Extra.Classified 2193565269916491221 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1129, 1942927608429133] ⟨pr1129, pr1942927608429133, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2176759377606249823, 2179431552997197823, 2180403066179597879, 2181209310610070791, 2181664533569769929, 2181979409224308583, 2182677059328900457, 2182956852754591267, 2184194271800240221, 2184360655184836339, 2186605516664263223, 2187440321397745079, 2188244662174353217, 2190515860546104809, 2190547629629608589, 2190916523894278207, 2190918413400154033, 2191158927213788137, 2191186622044626403, 2191231919557376383, 2191938698937907039, 2192214055437721057, 2192336388891861907, 2193565269916491221]
theorem checked : Safe Extra.Classified entries :=
  cons item2176759377606249823 (
  cons item2179431552997197823 (
  cons item2180403066179597879 (
  cons item2181209310610070791 (
  cons item2181664533569769929 (
  cons item2181979409224308583 (
  cons item2182677059328900457 (
  cons item2182956852754591267 (
  cons item2184194271800240221 (
  cons item2184360655184836339 (
  cons item2186605516664263223 (
  cons item2187440321397745079 (
  cons item2188244662174353217 (
  cons item2190515860546104809 (
  cons item2190547629629608589 (
  cons item2190916523894278207 (
  cons item2190918413400154033 (
  cons item2191158927213788137 (
  cons item2191186622044626403 (
  cons item2191231919557376383 (
  cons item2191938698937907039 (
  cons item2192214055437721057 (
  cons item2192336388891861907 (
  cons item2193565269916491221 (nil))))))))))))))))))))))))
end Sieve.Check15b133
