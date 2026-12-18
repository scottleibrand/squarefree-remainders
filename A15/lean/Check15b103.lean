import Extra
namespace Sieve.Check15b103
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr4729 : Nat.Prime 4729 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr125813 : Nat.Prime 125813 := 
  lucas 2 [2, 2, 71, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr21991 : Nat.Prime 21991 := 
  lucas 3 [2, 3, 5, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr615749 : Nat.Prime 615749 := 
  lucas 2 [2, 2, 7, 21991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr21991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1725151490975230789 : Extra.Classified 1725151490975230789 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 277, 4729, 125813, 615749] ⟨pr17, pr277, pr4729, pr125813, pr615749, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr20051 : Nat.Prime 20051 := 
  lucas 2 [2, 5, 5, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr163844449 : Nat.Prime 163844449 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 19, 43, 2089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr43, pr2089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr21893 : Nat.Prime 21893 := 
  lucas 2 [2, 2, 13, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28696372175657 : Nat.Prime 28696372175657 := 
  lucas 3 [2, 2, 2, 21893, 163844449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr21893, pr163844449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1726172875482296033 : Extra.Classified 1726172875482296033 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 20051, 28696372175657] ⟨pr3, pr20051, pr28696372175657, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr15053 : Nat.Prime 15053 := 
  lucas 2 [2, 2, 53, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr15031 : Nat.Prime 15031 := 
  lucas 3 [2, 3, 3, 5, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4028309 : Nat.Prime 4028309 := 
  lucas 2 [2, 2, 67, 15031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr15031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29470133793223 : Nat.Prime 29470133793223 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 15053, 4028309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr15053, pr4028309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7956936124170211 : Nat.Prime 7956936124170211 := 
  lucas 3 [2, 3, 3, 3, 5, 29470133793223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr29470133793223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1726655138944939883 : Extra.Classified 1726655138944939883 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 31, 7956936124170211] ⟨pr7, pr31, pr7956936124170211, trivial⟩ (by decide +kernel)⟩
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr982171 : Nat.Prime 982171 := 
  lucas 2 [2, 3, 3, 5, 7, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27500789 : Nat.Prime 27500789 := 
  lucas 2 [2, 2, 7, 982171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr982171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr130893239 : Nat.Prime 130893239 := 
  lucas 7 [2, 7, 41, 163, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr163, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr261786479 : Nat.Prime 261786479 := 
  lucas 11 [2, 130893239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr130893239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12565750993 : Nat.Prime 12565750993 := 
  lucas 7 [2, 2, 2, 2, 3, 261786479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr261786479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1727840333425167641 : Extra.Classified 1727840333425167641 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 27500789, 12565750993] ⟨pr5, pr27500789, pr12565750993, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr119279989 : Nat.Prime 119279989 := 
  lucas 2 [2, 2, 3, 3, 41, 211, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr211, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr150271077182003 : Nat.Prime 150271077182003 := 
  lucas 2 [2, 7, 29, 29, 107, 119279989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr29, pr107, pr119279989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1728267658670220599 : Extra.Classified 1728267658670220599 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 31, 53, 150271077182003] ⟨pr7, pr31, pr53, pr150271077182003, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr6421 : Nat.Prime 6421 := by norm_num
theorem pr911783 : Nat.Prime 911783 := 
  lucas 5 [2, 71, 6421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr6421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr680161 : Nat.Prime 680161 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 5, 13, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12242899 : Nat.Prime 12242899 := 
  lucas 3 [2, 3, 3, 680161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr680161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1729786735177803499 : Extra.Classified 1729786735177803499 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 47, 157, 911783, 12242899] ⟨pr3, pr7, pr47, pr157, pr911783, pr12242899, trivial⟩ (by decide +kernel)⟩
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr186299 : Nat.Prime 186299 := 
  lucas 2 [2, 7, 7, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr88667 : Nat.Prime 88667 := 
  lucas 2 [2, 43, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5852023 : Nat.Prime 5852023 := 
  lucas 3 [2, 3, 11, 88667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr88667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr245784967 : Nat.Prime 245784967 := 
  lucas 5 [2, 3, 7, 5852023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5852023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88482588121 : Nat.Prime 88482588121 := 
  lucas 26 [2, 2, 2, 3, 3, 5, 245784967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr245784967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1730842856857192891 : Extra.Classified 1730842856857192891 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7, 186299, 88482588121] ⟨pr3, pr5, pr7, pr186299, pr88482588121, trivial⟩ (by decide +kernel)⟩
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr18353 : Nat.Prime 18353 := 
  lucas 3 [2, 2, 2, 2, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104160346631137 : Nat.Prime 104160346631137 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 41, 131, 1223, 18353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr41, pr131, pr1223, pr18353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1731249121356128081 : Extra.Classified 1731249121356128081 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 1511, 104160346631137] ⟨pr11, pr1511, pr104160346631137, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr75367 : Nat.Prime 75367 := 
  lucas 3 [2, 3, 3, 53, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr53, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr488690179381 : Nat.Prime 488690179381 := 
  lucas 21 [2, 2, 3, 3, 5, 13, 17, 163, 75367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr17, pr163, pr75367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1732552804269279983 : Extra.Classified 1732552804269279983 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 347, 601, 488690179381] ⟨pr17, pr347, pr601, pr488690179381, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4127 : Nat.Prime 4127 := by norm_num
theorem pr33139811 : Nat.Prime 33139811 := 
  lucas 2 [2, 5, 11, 73, 4127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr73, pr4127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8609 : Nat.Prime 8609 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr52317254579 : Nat.Prime 52317254579 := 
  lucas 2 [2, 821, 3701, 8609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr821, pr3701, pr8609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1733783928786944633 : Extra.Classified 1733783928786944633 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [33139811, 52317254579] ⟨pr33139811, pr52317254579, trivial⟩ (by decide +kernel)⟩
theorem pr12239 : Nat.Prime 12239 := 
  lucas 13 [2, 29, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244781 : Nat.Prime 244781 := 
  lucas 2 [2, 2, 5, 12239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr12239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr65609 : Nat.Prime 65609 := 
  lucas 3 [2, 2, 2, 59, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr59, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr524873 : Nat.Prime 524873 := 
  lucas 3 [2, 2, 2, 65609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr65609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049747 : Nat.Prime 1049747 := 
  lucas 2 [2, 524873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr524873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157671044430457643 : Nat.Prime 157671044430457643 := 
  lucas 2 [2, 7, 41, 1069, 244781, 1049747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr1069, pr244781, pr1049747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1734381488735050457 : Extra.Classified 1734381488735050457 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 157671044430457643] ⟨pr11, pr157671044430457643, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr595613 : Nat.Prime 595613 := 
  lucas 2 [2, 2, 17, 19, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr171320512217 : Nat.Prime 171320512217 := 
  lucas 5 [2, 2, 2, 7, 7, 7, 7, 19, 19, 31, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr7, pr7, pr19, pr19, pr31, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1734692312132768389 : Extra.Classified 1734692312132768389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 595613, 171320512217] ⟨pr17, pr595613, pr171320512217, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr316501 : Nat.Prime 316501 := 
  lucas 6 [2, 2, 3, 5, 5, 5, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18990061 : Nat.Prime 18990061 := 
  lucas 6 [2, 2, 3, 5, 316501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr316501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2053211 : Nat.Prime 2053211 := 
  lucas 6 [2, 5, 23, 79, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr79, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4106423 : Nat.Prime 4106423 := 
  lucas 5 [2, 2053211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2053211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295662457 : Nat.Prime 295662457 := 
  lucas 5 [2, 2, 2, 3, 3, 4106423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr4106423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1734926260996526089 : Extra.Classified 1734926260996526089 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 103, 18990061, 295662457] ⟨pr3, pr103, pr18990061, pr295662457, trivial⟩ (by decide +kernel)⟩
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr114277 : Nat.Prime 114277 := 
  lucas 2 [2, 2, 3, 89, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr566813921 : Nat.Prime 566813921 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 31, 114277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr31, pr114277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr452317508959 : Nat.Prime 452317508959 := 
  lucas 6 [2, 3, 7, 19, 566813921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr566813921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1735200782156418959 : Extra.Classified 1735200782156418959 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 43, 2549, 452317508959] ⟨pr5, pr7, pr43, pr2549, pr452317508959, trivial⟩ (by decide +kernel)⟩
theorem pr26041 : Nat.Prime 26041 := 
  lucas 13 [2, 2, 2, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr5333 : Nat.Prime 5333 := by norm_num
theorem pr10667 : Nat.Prime 10667 := 
  lucas 2 [2, 5333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr12224383 : Nat.Prime 12224383 := 
  lucas 3 [2, 3, 191, 10667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr191, pr10667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2029247579 : Nat.Prime 2029247579 := 
  lucas 2 [2, 83, 12224383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr12224383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4058495159 : Nat.Prime 4058495159 := 
  lucas 11 [2, 2029247579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2029247579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66672958472053 : Nat.Prime 66672958472053 := 
  lucas 5 [2, 2, 3, 37, 37, 4058495159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr37, pr4058495159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1736230511570732237 : Extra.Classified 1736230511570732237 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [26041, 66672958472053] ⟨pr26041, pr66672958472053, trivial⟩ (by decide +kernel)⟩
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr27983 : Nat.Prime 27983 := 
  lucas 5 [2, 17, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4231 : Nat.Prime 4231 := by norm_num
theorem pr236792147 : Nat.Prime 236792147 := 
  lucas 2 [2, 4231, 27983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4231, pr27983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr1048449893 : Nat.Prime 1048449893 := 
  lucas 2 [2, 2, 7, 101, 173, 2143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr101, pr173, pr2143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1737852908297732921 : Extra.Classified 1737852908297732921 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 236792147, 1048449893] ⟨pr7, pr236792147, pr1048449893, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr219847 : Nat.Prime 219847 := 
  lucas 3 [2, 3, 11, 3331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr3331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr8377 : Nat.Prime 8377 := by norm_num
theorem pr226822321884679 : Nat.Prime 226822321884679 := 
  lucas 3 [2, 3, 13, 1579, 8377, 219847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1579, pr8377, pr219847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1738139452602295241 : Extra.Classified 1738139452602295241 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [79, 97, 226822321884679] ⟨pr79, pr97, pr226822321884679, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr61043 : Nat.Prime 61043 := 
  lucas 2 [2, 23, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2111 : Nat.Prime 2111 := by norm_num
theorem pr63331 : Nat.Prime 63331 := 
  lucas 2 [2, 3, 5, 2111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr690661 : Nat.Prime 690661 := 
  lucas 7 [2, 2, 3, 3, 3, 5, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1738193559740787487 : Extra.Classified 1738193559740787487 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 31, 61043, 63331, 690661] ⟨pr3, pr7, pr31, pr61043, pr63331, pr690661, trivial⟩ (by decide +kernel)⟩
theorem pr10520753 : Nat.Prime 10520753 := 
  lucas 5 [2, 2, 2, 2, 11, 23, 23, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr23, pr23, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr21067 : Nat.Prime 21067 := 
  lucas 2 [2, 3, 3511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr66467 : Nat.Prime 66467 := 
  lucas 2 [2, 167, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2800520579 : Nat.Prime 2800520579 := 
  lucas 2 [2, 21067, 66467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr21067, pr66467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1738351531701483241 : Extra.Classified 1738351531701483241 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [59, 10520753, 2800520579] ⟨pr59, pr10520753, pr2800520579, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr43591 : Nat.Prime 43591 := 
  lucas 11 [2, 3, 5, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr9622549 : Nat.Prime 9622549 := 
  lucas 2 [2, 2, 3, 3, 13, 29, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr29, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2829029407 : Nat.Prime 2829029407 := 
  lucas 6 [2, 3, 7, 7, 9622549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr9622549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347763022883114341 : Nat.Prime 347763022883114341 := 
  lucas 10 [2, 2, 3, 5, 47, 43591, 2829029407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr47, pr43591, pr2829029407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1738815114415571707 : Extra.Classified 1738815114415571707 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 347763022883114341] ⟨pr5, pr347763022883114341, trivial⟩ (by decide +kernel)⟩
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr201767 : Nat.Prime 201767 := 
  lucas 5 [2, 79, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15546931 : Nat.Prime 15546931 := 
  lucas 2 [2, 3, 5, 7, 101, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr101, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr507078701497 : Nat.Prime 507078701497 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 151, 15546931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr151, pr15546931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1739299722204069407 : Extra.Classified 1739299722204069407 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [17, 201767, 507078701497] ⟨pr17, pr201767, pr507078701497, trivial⟩ (by decide +kernel)⟩
theorem pr3209 : Nat.Prime 3209 := by norm_num
theorem pr2530357 : Nat.Prime 2530357 := 
  lucas 5 [2, 2, 3, 37, 41, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr41, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23869 : Nat.Prime 23869 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1739676849521872273 : Nat.Prime 1739676849521872273 := 
  lucas 7 [2, 2, 2, 2, 3, 11, 17, 3209, 23869, 2530357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr17, pr3209, pr23869, pr2530357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1739676849521872529 : Extra.Classified 1739676849521872529 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1739676849521872273] ⟨pr1739676849521872273, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr400711 : Nat.Prime 400711 := 
  lucas 3 [2, 3, 5, 19, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10531 : Nat.Prime 10531 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189559 : Nat.Prime 189559 := 
  lucas 3 [2, 3, 3, 10531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr10531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr758237 : Nat.Prime 758237 := 
  lucas 2 [2, 2, 189559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr189559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65208383 : Nat.Prime 65208383 := 
  lucas 5 [2, 43, 758237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr758237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1740422017611368023 : Extra.Classified 1740422017611368023 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [43, 1549, 400711, 65208383] ⟨pr43, pr1549, pr400711, pr65208383, trivial⟩ (by decide +kernel)⟩
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr84449 : Nat.Prime 84449 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr111959 : Nat.Prime 111959 := 
  lucas 7 [2, 7, 11, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr18311 : Nat.Prime 18311 := 
  lucas 13 [2, 5, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8200324997 : Nat.Prime 8200324997 := 
  lucas 2 [2, 2, 18311, 111959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr18311, pr111959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1741660752864211391 : Extra.Classified 1741660752864211391 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 503, 84449, 8200324997] ⟨pr5, pr503, pr84449, pr8200324997, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1725151490975230789, 1726172875482296033, 1726655138944939883, 1727840333425167641, 1728267658670220599, 1729786735177803499, 1730842856857192891, 1731249121356128081, 1732552804269279983, 1733783928786944633, 1734381488735050457, 1734692312132768389, 1734926260996526089, 1735200782156418959, 1736230511570732237, 1737852908297732921, 1738139452602295241, 1738193559740787487, 1738351531701483241, 1738815114415571707, 1739299722204069407, 1739676849521872529, 1740422017611368023, 1741660752864211391]
theorem checked : Safe Extra.Classified entries :=
  cons item1725151490975230789 (
  cons item1726172875482296033 (
  cons item1726655138944939883 (
  cons item1727840333425167641 (
  cons item1728267658670220599 (
  cons item1729786735177803499 (
  cons item1730842856857192891 (
  cons item1731249121356128081 (
  cons item1732552804269279983 (
  cons item1733783928786944633 (
  cons item1734381488735050457 (
  cons item1734692312132768389 (
  cons item1734926260996526089 (
  cons item1735200782156418959 (
  cons item1736230511570732237 (
  cons item1737852908297732921 (
  cons item1738139452602295241 (
  cons item1738193559740787487 (
  cons item1738351531701483241 (
  cons item1738815114415571707 (
  cons item1739299722204069407 (
  cons item1739676849521872529 (
  cons item1740422017611368023 (
  cons item1741660752864211391 (nil))))))))))))))))))))))))
end Sieve.Check15b103
