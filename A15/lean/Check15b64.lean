import Extra
namespace Sieve.Check15b64
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr46829 : Nat.Prime 46829 := 
  lucas 2 [2, 2, 23, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr13099 : Nat.Prime 13099 := 
  lucas 3 [2, 3, 37, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr202353353 : Nat.Prime 202353353 := 
  lucas 3 [2, 2, 2, 1931, 13099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1931, pr13099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1153371968978937583 : Extra.Classified 1153371968978937583 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 11, 2213, 46829, 202353353] ⟨pr5, pr11, pr2213, pr46829, pr202353353, trivial⟩ (by decide +kernel)⟩
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr1555819 : Nat.Prime 1555819 := 
  lucas 10 [2, 3, 11, 11, 2143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr2143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr261377593 : Nat.Prime 261377593 := 
  lucas 5 [2, 2, 2, 3, 7, 1555819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr1555819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr31729 : Nat.Prime 31729 := 
  lucas 7 [2, 2, 2, 2, 3, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2665237 : Nat.Prime 2665237 := 
  lucas 2 [2, 2, 3, 7, 31729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4413632473 : Nat.Prime 4413632473 := 
  lucas 5 [2, 2, 2, 3, 3, 23, 2665237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr23, pr2665237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1153624632179393873 : Extra.Classified 1153624632179393873 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [261377593, 4413632473] ⟨pr261377593, pr4413632473, trivial⟩ (by decide +kernel)⟩
theorem pr2857 : Nat.Prime 2857 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr29741 : Nat.Prime 29741 := 
  lucas 2 [2, 2, 5, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr4994128029701143 : Nat.Prime 4994128029701143 := 
  lucas 3 [2, 3, 3, 3, 23, 37, 1279, 2857, 29741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr37, pr1279, pr2857, pr29741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1153643574860980417 : Extra.Classified 1153643574860980417 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [3, 7, 11, 4994128029701143] ⟨pr3, pr7, pr11, pr4994128029701143, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr149419 : Nat.Prime 149419 := 
  lucas 3 [2, 3, 3, 3, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr58568707 : Nat.Prime 58568707 := 
  lucas 3 [2, 3, 3, 7, 17, 37, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr37, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234274829 : Nat.Prime 234274829 := 
  lucas 2 [2, 2, 58568707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr58568707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9839542819 : Nat.Prime 9839542819 := 
  lucas 2 [2, 3, 7, 234274829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr234274829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1154118499050648433 : Extra.Classified 1154118499050648433 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 157, 149419, 9839542819] ⟨pr5, pr157, pr149419, pr9839542819, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr9749 : Nat.Prime 9749 := by norm_num
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr11083 : Nat.Prime 11083 := 
  lucas 2 [2, 3, 1847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66499 : Nat.Prime 66499 := 
  lucas 2 [2, 3, 11083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr128875063 : Nat.Prime 128875063 := 
  lucas 7 [2, 3, 17, 19, 66499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr66499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1154560219286490983 : Extra.Classified 1154560219286490983 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [797, 1153, 9749, 128875063] ⟨pr797, pr1153, pr9749, pr128875063, trivial⟩ (by decide +kernel)⟩
theorem pr6781 : Nat.Prime 6781 := by norm_num
theorem pr1003589 : Nat.Prime 1003589 := 
  lucas 2 [2, 2, 37, 6781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr6781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44157917 : Nat.Prime 44157917 := 
  lucas 2 [2, 2, 11, 1003589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1003589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26881 : Nat.Prime 26881 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr219832819 : Nat.Prime 219832819 := 
  lucas 3 [2, 3, 29, 47, 26881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr47, pr26881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1155175765658088833 : Extra.Classified 1155175765658088833 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 17, 44157917, 219832819] ⟨pr7, pr17, pr44157917, pr219832819, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr18207617 : Nat.Prime 18207617 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 7, 2903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr2903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr16496101003 : Nat.Prime 16496101003 := 
  lucas 5 [2, 3, 151, 18207617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr151, pr18207617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr336388491653177 : Nat.Prime 336388491653177 := 
  lucas 3 [2, 2, 2, 2549, 16496101003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2549, pr16496101003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1156167245811985733 : Extra.Classified 1156167245811985733 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 491, 336388491653177] ⟨pr7, pr491, pr336388491653177, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22343 : Nat.Prime 22343 := 
  lucas 5 [2, 11171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44687 : Nat.Prime 44687 := 
  lucas 5 [2, 22343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1059169 : Nat.Prime 1059169 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 11, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr41131 : Nat.Prime 41131 := 
  lucas 10 [2, 3, 3, 5, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8143939 : Nat.Prime 8143939 := 
  lucas 2 [2, 3, 3, 11, 41131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr41131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1156384409647922183 : Extra.Classified 1156384409647922183 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 44687, 1059169, 8143939] ⟨pr3, pr44687, pr1059169, pr8143939, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr8629 : Nat.Prime 8629 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr35831 : Nat.Prime 35831 := 
  lucas 11 [2, 5, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71663 : Nat.Prime 71663 := 
  lucas 5 [2, 35831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr35831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21068923 : Nat.Prime 21068923 := 
  lucas 3 [2, 3, 7, 7, 71663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr71663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr266160670334089 : Nat.Prime 266160670334089 := 
  lucas 13 [2, 2, 2, 3, 61, 8629, 21068923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr61, pr8629, pr21068923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1156468112601616721 : Extra.Classified 1156468112601616721 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 11, 79, 266160670334089] ⟨pr5, pr11, pr79, pr266160670334089, trivial⟩ (by decide +kernel)⟩
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr2539 : Nat.Prime 2539 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr195493 : Nat.Prime 195493 := 
  lucas 5 [2, 2, 3, 11, 1481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr47923154021 : Nat.Prime 47923154021 := 
  lucas 2 [2, 2, 5, 7, 17, 103, 195493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr17, pr103, pr195493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1156538821003827223 : Extra.Classified 1156538821003827223 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 1901, 2539, 47923154021] ⟨pr5, pr1901, pr2539, pr47923154021, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr3999949 : Nat.Prime 3999949 := 
  lucas 2 [2, 2, 3, 257, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr257, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr20051 : Nat.Prime 20051 := 
  lucas 2 [2, 5, 5, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49565440032583 : Nat.Prime 49565440032583 := 
  lucas 3 [2, 3, 103, 20051, 3999949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr20051, pr3999949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1157799113721122681 : Extra.Classified 1157799113721122681 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 47, 71, 49565440032583] ⟨pr7, pr47, pr71, pr49565440032583, trivial⟩ (by decide +kernel)⟩
theorem pr5528737 : Nat.Prime 5528737 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr102967 : Nat.Prime 102967 := 
  lucas 3 [2, 3, 131, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr131, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28212959 : Nat.Prime 28212959 := 
  lucas 11 [2, 137, 102967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr102967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29962162459 : Nat.Prime 29962162459 := 
  lucas 3 [2, 3, 3, 59, 28212959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59, pr28212959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1159570413309590237 : Extra.Classified 1159570413309590237 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 5528737, 29962162459] ⟨pr7, pr5528737, pr29962162459, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10909 : Nat.Prime 10909 := 
  lucas 2 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr2454637 : Nat.Prime 2454637 := 
  lucas 5 [2, 2, 3, 59, 3467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr3467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91233948017 : Nat.Prime 91233948017 := 
  lucas 3 [2, 2, 2, 2, 23, 101, 2454637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr101, pr2454637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr106378783387823 : Nat.Prime 106378783387823 := 
  lucas 5 [2, 11, 53, 91233948017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr91233948017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1160486147977769299 : Extra.Classified 1160486147977769299 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [10909, 106378783387823] ⟨pr10909, pr106378783387823, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr659951 : Nat.Prime 659951 := 
  lucas 19 [2, 5, 5, 67, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr67, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7919413 : Nat.Prime 7919413 := 
  lucas 2 [2, 2, 3, 659951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr659951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79194131 : Nat.Prime 79194131 := 
  lucas 2 [2, 5, 7919413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7919413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68898893971 : Nat.Prime 68898893971 := 
  lucas 13 [2, 3, 5, 29, 79194131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr79194131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr413393363827 : Nat.Prime 413393363827 := 
  lucas 5 [2, 3, 68898893971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr68898893971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1162006992987966857 : Extra.Classified 1162006992987966857 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 13, 17, 23, 79, 413393363827] ⟨pr7, pr13, pr17, pr23, pr79, pr413393363827, trivial⟩ (by decide +kernel)⟩
theorem pr4507 : Nat.Prime 4507 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr101197 : Nat.Prime 101197 := 
  lucas 2 [2, 2, 3, 3, 3, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7893367 : Nat.Prime 7893367 := 
  lucas 3 [2, 3, 13, 101197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr101197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78933671 : Nat.Prime 78933671 := 
  lucas 13 [2, 5, 7893367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7893367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10892846599 : Nat.Prime 10892846599 := 
  lucas 3 [2, 3, 23, 78933671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr78933671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3142019815788353 : Nat.Prime 3142019815788353 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 4507, 10892846599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr4507, pr10892846599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr232509466368338123 : Nat.Prime 232509466368338123 := 
  lucas 2 [2, 37, 3142019815788353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr3142019815788353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1162547331841690679 : Extra.Classified 1162547331841690679 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 232509466368338123] ⟨pr5, pr232509466368338123, trivial⟩ (by decide +kernel)⟩
theorem pr4649 : Nat.Prime 4649 := by norm_num
theorem pr93059 : Nat.Prime 93059 := 
  lucas 2 [2, 7, 17, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6359 : Nat.Prime 6359 := by norm_num
theorem pr50873 : Nat.Prime 50873 := 
  lucas 3 [2, 2, 2, 6359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr6359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127996469 : Nat.Prime 127996469 := 
  lucas 2 [2, 2, 17, 37, 50873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr37, pr50873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1162880830165141091 : Extra.Classified 1162880830165141091 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 4649, 93059, 127996469] ⟨pr3, pr7, pr4649, pr93059, pr127996469, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr8693 : Nat.Prime 8693 := by norm_num
theorem pr782371 : Nat.Prime 782371 := 
  lucas 7 [2, 3, 3, 5, 8693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr8693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59663 : Nat.Prime 59663 := 
  lucas 5 [2, 23, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1909217 : Nat.Prime 1909217 := 
  lucas 3 [2, 2, 2, 2, 2, 59663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr59663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr800631783239753 : Nat.Prime 800631783239753 := 
  lucas 3 [2, 2, 2, 67, 782371, 1909217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr67, pr782371, pr1909217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1163317981047361141 : Extra.Classified 1163317981047361141 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1453, 800631783239753] ⟨pr1453, pr800631783239753, trivial⟩ (by decide +kernel)⟩
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr12163 : Nat.Prime 12163 := 
  lucas 5 [2, 3, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr101793187 : Nat.Prime 101793187 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 3, 11, 11, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr11, pr11, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4160898311813 : Nat.Prime 4160898311813 := 
  lucas 2 [2, 2, 11, 929, 101793187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr929, pr101793187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1164007141831391321 : Extra.Classified 1164007141831391321 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [23, 12163, 4160898311813] ⟨pr23, pr12163, pr4160898311813, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr342211 : Nat.Prime 342211 := 
  lucas 3 [2, 3, 5, 11, 17, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr17, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1032470435239 : Nat.Prime 1032470435239 := 
  lucas 6 [2, 3, 11, 17, 2689, 342211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr2689, pr342211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1165102619820239227 : Extra.Classified 1165102619820239227 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [547, 2063, 1032470435239] ⟨pr547, pr2063, pr1032470435239, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr82699 : Nat.Prime 82699 := 
  lucas 3 [2, 3, 7, 11, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18855373 : Nat.Prime 18855373 := 
  lucas 2 [2, 2, 3, 19, 82699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr82699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1165240017520207303 : Extra.Classified 1165240017520207303 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [211, 281, 1009, 1033, 18855373] ⟨pr211, pr281, pr1009, pr1033, pr18855373, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr32401 : Nat.Prime 32401 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr137244026197 : Nat.Prime 137244026197 := 
  lucas 13 [2, 2, 3, 3, 97, 1213, 32401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr97, pr1213, pr32401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2195904419153 : Nat.Prime 2195904419153 := 
  lucas 3 [2, 2, 2, 2, 137244026197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr137244026197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12637 : Nat.Prime 12637 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55499288289672923 : Nat.Prime 55499288289672923 := 
  lucas 2 [2, 12637, 2195904419153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12637, pr2195904419153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1165485054083131399 : Extra.Classified 1165485054083131399 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 55499288289672923] ⟨pr3, pr7, pr55499288289672923, trivial⟩ (by decide +kernel)⟩
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr4594969 : Nat.Prime 4594969 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 3, 7, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr26561 : Nat.Prime 26561 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7583 : Nat.Prime 7583 := by norm_num
theorem pr36254171341 : Nat.Prime 36254171341 := 
  lucas 6 [2, 2, 3, 3, 5, 7583, 26561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7583, pr26561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1166107554028084259 : Extra.Classified 1166107554028084259 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 4594969, 36254171341] ⟨pr7, pr4594969, pr36254171341, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr906329 : Nat.Prime 906329 := 
  lucas 3 [2, 2, 2, 193, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr193, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34440503 : Nat.Prime 34440503 := 
  lucas 5 [2, 19, 906329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr906329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr363317 : Nat.Prime 363317 := 
  lucas 2 [2, 2, 61, 1489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr1489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72663401 : Nat.Prime 72663401 := 
  lucas 3 [2, 2, 2, 5, 5, 363317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr363317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145326803 : Nat.Prime 145326803 := 
  lucas 2 [2, 72663401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr72663401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1166194869365552989 : Extra.Classified 1166194869365552989 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [233, 34440503, 145326803] ⟨pr233, pr34440503, pr145326803, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr26981 : Nat.Prime 26981 := 
  lucas 3 [2, 2, 5, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20289713 : Nat.Prime 20289713 := 
  lucas 3 [2, 2, 2, 2, 47, 26981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr47, pr26981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1557549476348389 : Nat.Prime 1557549476348389 := 
  lucas 2 [2, 2, 3, 47, 131, 1039, 20289713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr131, pr1039, pr20289713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1166604557784943873 : Extra.Classified 1166604557784943873 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 107, 1557549476348389] ⟨pr7, pr107, pr1557549476348389, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1153371968978937583, 1153624632179393873, 1153643574860980417, 1154118499050648433, 1154560219286490983, 1155175765658088833, 1156167245811985733, 1156384409647922183, 1156468112601616721, 1156538821003827223, 1157799113721122681, 1159570413309590237, 1160486147977769299, 1162006992987966857, 1162547331841690679, 1162880830165141091, 1163317981047361141, 1164007141831391321, 1165102619820239227, 1165240017520207303, 1165485054083131399, 1166107554028084259, 1166194869365552989, 1166604557784943873]
theorem checked : Safe Extra.Classified entries :=
  cons item1153371968978937583 (
  cons item1153624632179393873 (
  cons item1153643574860980417 (
  cons item1154118499050648433 (
  cons item1154560219286490983 (
  cons item1155175765658088833 (
  cons item1156167245811985733 (
  cons item1156384409647922183 (
  cons item1156468112601616721 (
  cons item1156538821003827223 (
  cons item1157799113721122681 (
  cons item1159570413309590237 (
  cons item1160486147977769299 (
  cons item1162006992987966857 (
  cons item1162547331841690679 (
  cons item1162880830165141091 (
  cons item1163317981047361141 (
  cons item1164007141831391321 (
  cons item1165102619820239227 (
  cons item1165240017520207303 (
  cons item1165485054083131399 (
  cons item1166107554028084259 (
  cons item1166194869365552989 (
  cons item1166604557784943873 (nil))))))))))))))))))))))))
end Sieve.Check15b64
