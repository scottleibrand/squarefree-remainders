import Extra
namespace Sieve.Check15b72
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr54358709 : Nat.Prime 54358709 := 
  lucas 2 [2, 2, 43, 53, 67, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr53, pr67, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr108717419 : Nat.Prime 108717419 := 
  lucas 2 [2, 54358709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr54358709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr22512550822007 : Nat.Prime 22512550822007 := 
  lucas 5 [2, 7, 7, 2113, 108717419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr2113, pr108717419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1270856006453117173 : Extra.Classified 1270856006453117173 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 607, 22512550822007] ⟨pr3, pr31, pr607, pr22512550822007, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr10837 : Nat.Prime 10837 := 
  lucas 2 [2, 2, 3, 3, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr234480217 : Nat.Prime 234480217 := 
  lucas 10 [2, 2, 2, 3, 19, 23, 79, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr23, pr79, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2344802171 : Nat.Prime 2344802171 := 
  lucas 2 [2, 5, 234480217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr234480217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1118067329593589 : Nat.Prime 1118067329593589 := 
  lucas 2 [2, 2, 11, 10837, 2344802171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr10837, pr2344802171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1271242553747911717 : Extra.Classified 1271242553747911717 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 379, 1118067329593589] ⟨pr3, pr379, pr1118067329593589, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr5711 : Nat.Prime 5711 := by norm_num
theorem pr11423 : Nat.Prime 11423 := 
  lucas 5 [2, 5711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11681 : Nat.Prime 11681 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr255883987 : Nat.Prime 255883987 := 
  lucas 2 [2, 3, 3, 1217, 11681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1217, pr11681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1273578729213138727 : Extra.Classified 1273578729213138727 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 59, 211, 11423, 255883987] ⟨pr5, pr7, pr59, pr211, pr11423, pr255883987, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr26879 : Nat.Prime 26879 := 
  lucas 13 [2, 89, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53759 : Nat.Prime 53759 := 
  lucas 17 [2, 26879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr26879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr1015423 : Nat.Prime 1015423 := 
  lucas 3 [2, 3, 83, 2039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr2039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54037 : Nat.Prime 54037 := 
  lucas 2 [2, 2, 3, 3, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7781329 : Nat.Prime 7781329 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 54037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr54037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1274304481684983283 : Extra.Classified 1274304481684983283 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 53759, 1015423, 7781329] ⟨pr3, pr53759, pr1015423, pr7781329, trivial⟩ (by decide +kernel)⟩
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr30983 : Nat.Prime 30983 := 
  lucas 5 [2, 7, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr223681 : Nat.Prime 223681 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 5, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1274781230199991991 : Extra.Classified 1274781230199991991 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [389, 509, 929, 30983, 223681] ⟨pr389, pr509, pr929, pr30983, pr223681, trivial⟩ (by decide +kernel)⟩
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr27997 : Nat.Prime 27997 := 
  lucas 5 [2, 2, 3, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr3873647 : Nat.Prime 3873647 := 
  lucas 13 [2, 7, 7, 29, 29, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr29, pr29, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45544420097089 : Nat.Prime 45544420097089 := 
  lucas 41 [2, 2, 2, 2, 2, 2, 3, 11, 19, 293, 3873647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr19, pr293, pr3873647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1275107129458201757 : Extra.Classified 1275107129458201757 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [27997, 45544420097089] ⟨pr27997, pr45544420097089, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr27179 : Nat.Prime 27179 := 
  lucas 2 [2, 107, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr81967 : Nat.Prime 81967 := 
  lucas 5 [2, 3, 19, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1275155594221834957 : Extra.Classified 1275155594221834957 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [13, 61, 601, 1201, 27179, 81967] ⟨pr13, pr61, pr601, pr1201, pr27179, pr81967, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr165941 : Nat.Prime 165941 := 
  lucas 7 [2, 2, 5, 8297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr8297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr522050387 : Nat.Prime 522050387 := 
  lucas 2 [2, 11, 11, 13, 165941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr13, pr165941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44896333283 : Nat.Prime 44896333283 := 
  lucas 2 [2, 43, 522050387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr522050387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1276996958206691017 : Extra.Classified 1276996958206691017 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 487, 11681, 44896333283] ⟨pr5, pr487, pr11681, pr44896333283, trivial⟩ (by decide +kernel)⟩
theorem pr3823 : Nat.Prime 3823 := by norm_num
theorem pr114691 : Nat.Prime 114691 := 
  lucas 2 [2, 3, 5, 3823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr3823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2801 : Nat.Prime 2801 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr88643 : Nat.Prime 88643 := 
  lucas 2 [2, 23, 41, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr41, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113906074522853 : Nat.Prime 113906074522853 := 
  lucas 2 [2, 2, 2801, 88643, 114691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2801, pr88643, pr114691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr182477531385610507 : Nat.Prime 182477531385610507 := 
  lucas 3 [2, 3, 3, 89, 113906074522853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr89, pr113906074522853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1277342719699273805 : Extra.Classified 1277342719699273805 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 182477531385610507] ⟨pr7, pr182477531385610507, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr2798981 : Nat.Prime 2798981 := 
  lucas 2 [2, 2, 5, 349, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr349, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24109 : Nat.Prime 24109 := 
  lucas 2 [2, 2, 3, 7, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433963 : Nat.Prime 433963 := 
  lucas 2 [2, 3, 3, 24109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr24109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5207557 : Nat.Prime 5207557 := 
  lucas 2 [2, 2, 3, 433963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr433963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1278346044378171199 : Extra.Classified 1278346044378171199 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 11, 17, 67, 2798981, 5207557] ⟨pr7, pr11, pr17, pr67, pr2798981, pr5207557, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr11729989 : Nat.Prime 11729989 := 
  lucas 7 [2, 2, 3, 3, 3, 313, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr313, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3058051 : Nat.Prime 3058051 := 
  lucas 3 [2, 3, 5, 5, 19, 29, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr19, pr29, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr275224591 : Nat.Prime 275224591 := 
  lucas 3 [2, 3, 3, 5, 3058051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr3058051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36329646013 : Nat.Prime 36329646013 := 
  lucas 2 [2, 2, 3, 11, 275224591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr275224591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1278439044319152083 : Extra.Classified 1278439044319152083 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 11729989, 36329646013] ⟨pr3, pr11729989, pr36329646013, trivial⟩ (by decide +kernel)⟩
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr14369 : Nat.Prime 14369 := 
  lucas 3 [2, 2, 2, 2, 2, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1011583 : Nat.Prime 1011583 := 
  lucas 3 [2, 3, 3, 3, 11, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125436293 : Nat.Prime 125436293 := 
  lucas 2 [2, 2, 31, 1011583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr1011583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3261343619 : Nat.Prime 3261343619 := 
  lucas 2 [2, 13, 125436293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr125436293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45658810667 : Nat.Prime 45658810667 := 
  lucas 5 [2, 7, 3261343619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3261343619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1278683256974066239 : Extra.Classified 1278683256974066239 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1949, 14369, 45658810667] ⟨pr1949, pr14369, pr45658810667, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr815280689 : Nat.Prime 815280689 := 
  lucas 3 [2, 2, 2, 2, 43, 457, 2593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr457, pr2593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10151 : Nat.Prime 10151 := 
  lucas 7 [2, 5, 5, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3735569 : Nat.Prime 3735569 := 
  lucas 6 [2, 2, 2, 2, 23, 10151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr10151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156893899 : Nat.Prime 156893899 := 
  lucas 7 [2, 3, 7, 3735569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr3735569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr255825132153232823 : Nat.Prime 255825132153232823 := 
  lucas 5 [2, 156893899, 815280689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr156893899, pr815280689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1279125660766165139 : Extra.Classified 1279125660766165139 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 255825132153232823] ⟨pr5, pr255825132153232823, trivial⟩ (by decide +kernel)⟩
theorem pr6287 : Nat.Prime 6287 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr133213 : Nat.Prime 133213 := 
  lucas 2 [2, 2, 3, 17, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr19836137 : Nat.Prime 19836137 := 
  lucas 3 [2, 2, 2, 1321, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1321, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1279198358700103921 : Extra.Classified 1279198358700103921 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 11, 6287, 133213, 19836137] ⟨pr7, pr11, pr6287, pr133213, pr19836137, trivial⟩ (by decide +kernel)⟩
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr383527 : Nat.Prime 383527 := 
  lucas 5 [2, 3, 3, 11, 13, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr13, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr11783 : Nat.Prime 11783 := 
  lucas 5 [2, 43, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23567 : Nat.Prime 23567 := 
  lucas 5 [2, 11783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93655259 : Nat.Prime 93655259 := 
  lucas 2 [2, 1987, 23567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1987, pr23567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1279984986676498183 : Extra.Classified 1279984986676498183 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7127, 383527, 93655259] ⟨pr5, pr7127, pr383527, pr93655259, trivial⟩ (by decide +kernel)⟩
theorem pr6197 : Nat.Prime 6197 := by norm_num
theorem pr557731 : Nat.Prime 557731 := 
  lucas 3 [2, 3, 3, 5, 6197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr6197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr4909 : Nat.Prime 4909 := by norm_num
theorem pr107999 : Nat.Prime 107999 := 
  lucas 13 [2, 11, 4909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136942733 : Nat.Prime 136942733 := 
  lucas 2 [2, 2, 317, 107999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr317, pr107999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821656399 : Nat.Prime 821656399 := 
  lucas 3 [2, 3, 136942733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr136942733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1280845769972519857 : Extra.Classified 1280845769972519857 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 13, 43, 557731, 821656399] ⟨pr5, pr13, pr43, pr557731, pr821656399, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr421717 : Nat.Prime 421717 := 
  lucas 5 [2, 2, 3, 113, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr832469359 : Nat.Prime 832469359 := 
  lucas 3 [2, 3, 7, 47, 421717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr47, pr421717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr18223 : Nat.Prime 18223 := 
  lucas 3 [2, 3, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41384003144067497 : Nat.Prime 41384003144067497 := 
  lucas 3 [2, 2, 2, 11, 31, 18223, 832469359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr31, pr18223, pr832469359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1282904097466092439 : Extra.Classified 1282904097466092439 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [31, 41384003144067497] ⟨pr31, pr41384003144067497, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr76231 : Nat.Prime 76231 := 
  lucas 6 [2, 3, 3, 5, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr205671239 : Nat.Prime 205671239 := 
  lucas 7 [2, 19, 71, 76231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr71, pr76231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1283160656059708927 : Extra.Classified 1283160656059708927 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [19, 421, 643, 1213, 205671239] ⟨pr19, pr421, pr643, pr1213, pr205671239, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr73561 : Nat.Prime 73561 := 
  lucas 13 [2, 2, 2, 3, 5, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr3967 : Nat.Prime 3967 := by norm_num
theorem pr48869409529 : Nat.Prime 48869409529 := 
  lucas 7 [2, 2, 2, 3, 3, 23, 43, 173, 3967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr23, pr43, pr173, pr3967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1283373100467508549 : Extra.Classified 1283373100467508549 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 73561, 48869409529] ⟨pr3, pr7, pr17, pr73561, pr48869409529, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr13219 : Nat.Prime 13219 := 
  lucas 3 [2, 3, 2203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr450481 : Nat.Prime 450481 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr782582144094703 : Nat.Prime 782582144094703 := 
  lucas 5 [2, 3, 3, 7, 7, 149, 13219, 450481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr7, pr149, pr13219, pr450481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1284217298459407687 : Extra.Classified 1284217298459407687 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 547, 782582144094703] ⟨pr3, pr547, pr782582144094703, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr3389 : Nat.Prime 3389 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr16127 : Nat.Prime 16127 := 
  lucas 5 [2, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr327926419 : Nat.Prime 327926419 := 
  lucas 2 [2, 3, 3389, 16127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3389, pr16127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5902675543 : Nat.Prime 5902675543 := 
  lucas 6 [2, 3, 3, 327926419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr327926419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353345963355067 : Nat.Prime 353345963355067 := 
  lucas 3 [2, 3, 11, 907, 5902675543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr907, pr5902675543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1284412576795668553 : Extra.Classified 1284412576795668553 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 727, 353345963355067] ⟨pr5, pr727, pr353345963355067, trivial⟩ (by decide +kernel)⟩
theorem pr210913 : Nat.Prime 210913 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 13, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr142971991 : Nat.Prime 142971991 := 
  lucas 12 [2, 3, 5, 7, 43, 71, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr43, pr71, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1284437382251870981 : Extra.Classified 1284437382251870981 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 1217, 210913, 142971991] ⟨pr5, pr7, pr1217, pr210913, pr142971991, trivial⟩ (by decide +kernel)⟩
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr392927 : Nat.Prime 392927 := 
  lucas 5 [2, 223, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr156719 : Nat.Prime 156719 := 
  lucas 19 [2, 127, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6768380173 : Nat.Prime 6768380173 := 
  lucas 6 [2, 2, 3, 59, 61, 156719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr61, pr156719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1284528509742171289 : Extra.Classified 1284528509742171289 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 23, 392927, 6768380173] ⟨pr3, pr7, pr23, pr392927, pr6768380173, trivial⟩ (by decide +kernel)⟩
theorem pr10253 : Nat.Prime 10253 := 
  lucas 2 [2, 2, 11, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20507 : Nat.Prime 20507 := 
  lucas 2 [2, 10253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr6267449489338663 : Nat.Prime 6267449489338663 := 
  lucas 6 [2, 3, 59, 73, 2593, 4561, 20507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr73, pr2593, pr4561, pr20507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1284827145314426939 : Extra.Classified 1284827145314426939 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 41, 6267449489338663] ⟨pr5, pr41, pr6267449489338663, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1270856006453117173, 1271242553747911717, 1273578729213138727, 1274304481684983283, 1274781230199991991, 1275107129458201757, 1275155594221834957, 1276996958206691017, 1277342719699273805, 1278346044378171199, 1278439044319152083, 1278683256974066239, 1279125660766165139, 1279198358700103921, 1279984986676498183, 1280845769972519857, 1282904097466092439, 1283160656059708927, 1283373100467508549, 1284217298459407687, 1284412576795668553, 1284437382251870981, 1284528509742171289, 1284827145314426939]
theorem checked : Safe Extra.Classified entries :=
  cons item1270856006453117173 (
  cons item1271242553747911717 (
  cons item1273578729213138727 (
  cons item1274304481684983283 (
  cons item1274781230199991991 (
  cons item1275107129458201757 (
  cons item1275155594221834957 (
  cons item1276996958206691017 (
  cons item1277342719699273805 (
  cons item1278346044378171199 (
  cons item1278439044319152083 (
  cons item1278683256974066239 (
  cons item1279125660766165139 (
  cons item1279198358700103921 (
  cons item1279984986676498183 (
  cons item1280845769972519857 (
  cons item1282904097466092439 (
  cons item1283160656059708927 (
  cons item1283373100467508549 (
  cons item1284217298459407687 (
  cons item1284412576795668553 (
  cons item1284437382251870981 (
  cons item1284528509742171289 (
  cons item1284827145314426939 (nil))))))))))))))))))))))))
end Sieve.Check15b72
