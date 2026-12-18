import Extra
namespace Sieve.Check15b96
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr22159 : Nat.Prime 22159 := 
  lucas 6 [2, 3, 3, 1231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49857751 : Nat.Prime 49857751 := 
  lucas 11 [2, 3, 3, 5, 5, 5, 22159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr22159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2111 : Nat.Prime 2111 := by norm_num
theorem pr1913021977 : Nat.Prime 1913021977 := 
  lucas 5 [2, 2, 2, 3, 61, 619, 2111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr61, pr619, pr2111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1621442547575493871 : Extra.Classified 1621442547575493871 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 49857751, 1913021977] ⟨pr17, pr49857751, pr1913021977, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr6689 : Nat.Prime 6689 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13901 : Nat.Prime 13901 := 
  lucas 2 [2, 2, 5, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27803 : Nat.Prime 27803 := 
  lucas 2 [2, 13901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr3969863 : Nat.Prime 3969863 := 
  lucas 5 [2, 13, 179, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr179, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1476584723030843 : Nat.Prime 1476584723030843 := 
  lucas 2 [2, 6689, 27803, 3969863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6689, pr27803, pr3969863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1622766610610896585 : Extra.Classified 1622766610610896585 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 157, 1476584723030843] ⟨pr7, pr157, pr1476584723030843, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr5857 : Nat.Prime 5857 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr70121 : Nat.Prime 70121 := 
  lucas 6 [2, 2, 2, 5, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr46633 : Nat.Prime 46633 := 
  lucas 5 [2, 2, 2, 3, 29, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11938049 : Nat.Prime 11938049 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 46633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr46633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1622873526946336739 : Extra.Classified 1622873526946336739 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [331, 5857, 70121, 11938049] ⟨pr331, pr5857, pr70121, pr11938049, trivial⟩ (by decide +kernel)⟩
theorem pr4133 : Nat.Prime 4133 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5455561 : Nat.Prime 5455561 := 
  lucas 19 [2, 2, 2, 3, 5, 11, 4133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr4133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr436499435611 : Nat.Prime 436499435611 := 
  lucas 3 [2, 3, 3, 5, 7, 127, 5455561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr127, pr5455561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr3891828967907677 : Nat.Prime 3891828967907677 := 
  lucas 2 [2, 2, 3, 743, 436499435611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr743, pr436499435611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1622892679617501821 : Extra.Classified 1622892679617501821 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 139, 3891828967907677] ⟨pr3, pr139, pr3891828967907677, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr23041 : Nat.Prime 23041 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr127140239 : Nat.Prime 127140239 := 
  lucas 7 [2, 31, 89, 23041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr89, pr23041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr41649825123523961 : Nat.Prime 41649825123523961 := 
  lucas 17 [2, 2, 2, 5, 7, 19, 139, 443, 127140239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr19, pr139, pr443, pr127140239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1624343179817436527 : Extra.Classified 1624343179817436527 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 13, 41649825123523961] ⟨pr3, pr13, pr41649825123523961, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr184157977 : Nat.Prime 184157977 := 
  lucas 10 [2, 2, 2, 3, 73, 257, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr73, pr257, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr464767 : Nat.Prime 464767 := 
  lucas 5 [2, 3, 71, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr420149369 : Nat.Prime 420149369 := 
  lucas 3 [2, 2, 2, 113, 464767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr113, pr464767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1624851014490196789 : Extra.Classified 1624851014490196789 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 184157977, 420149369] ⟨pr3, pr7, pr184157977, pr420149369, trivial⟩ (by decide +kernel)⟩
theorem pr2777 : Nat.Prime 2777 := by norm_num
theorem pr5171 : Nat.Prime 5171 := by norm_num
theorem pr10343 : Nat.Prime 10343 := 
  lucas 5 [2, 5171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr2136019 : Nat.Prime 2136019 := 
  lucas 7 [2, 3, 19, 41, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr41, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8082695897 : Nat.Prime 8082695897 := 
  lucas 3 [2, 2, 2, 11, 43, 2136019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr43, pr2136019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1625087252678661571 : Extra.Classified 1625087252678661571 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 2777, 10343, 8082695897] ⟨pr7, pr2777, pr10343, pr8082695897, trivial⟩ (by decide +kernel)⟩
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr173969 : Nat.Prime 173969 := 
  lucas 3 [2, 2, 2, 2, 83, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr83, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr238789 : Nat.Prime 238789 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6686093 : Nat.Prime 6686093 := 
  lucas 3 [2, 2, 7, 238789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr238789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13372187 : Nat.Prime 13372187 := 
  lucas 2 [2, 6686093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6686093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4091889223 : Nat.Prime 4091889223 := 
  lucas 3 [2, 3, 3, 17, 13372187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr13372187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1625180663446987133 : Extra.Classified 1625180663446987133 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 761, 173969, 4091889223] ⟨pr3, pr761, pr173969, pr4091889223, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1531669 : Nat.Prime 1531669 := 
  lucas 6 [2, 2, 3, 109, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr109, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr9013 : Nat.Prime 9013 := by norm_num
theorem pr31130903 : Nat.Prime 31130903 := 
  lucas 5 [2, 11, 157, 9013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr157, pr9013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1625296800841409203 : Nat.Prime 1625296800841409203 := 
  lucas 2 [2, 3, 13, 19, 23, 1531669, 31130903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19, pr23, pr1531669, pr31130903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1625296800841409459 : Extra.Classified 1625296800841409459 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1625296800841409203] ⟨pr1625296800841409203, trivial⟩ (by decide +kernel)⟩
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr27581 : Nat.Prime 27581 := 
  lucas 2 [2, 2, 5, 7, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2978749 : Nat.Prime 2978749 := 
  lucas 2 [2, 2, 3, 3, 3, 27581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr27581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr615157177827223 : Nat.Prime 615157177827223 := 
  lucas 3 [2, 3, 3, 3, 37, 41, 2521, 2978749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr37, pr41, pr2521, pr2978749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1625860420997350421 : Extra.Classified 1625860420997350421 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 881, 615157177827223] ⟨pr3, pr881, pr615157177827223, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1531 : Nat.Prime 1531 := by norm_num
theorem pr2633321 : Nat.Prime 2633321 := 
  lucas 7 [2, 2, 2, 5, 43, 1531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr43, pr1531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr87476299 : Nat.Prime 87476299 := 
  lucas 2 [2, 3, 7, 13, 131, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr131, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1626523769797550723 : Extra.Classified 1626523769797550723 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [23, 307, 2633321, 87476299] ⟨pr23, pr307, pr2633321, pr87476299, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr7829 : Nat.Prime 7829 := by norm_num
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr627478693 : Nat.Prime 627478693 := 
  lucas 11 [2, 2, 3, 6679, 7829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6679, pr7829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1628218060554653507 : Extra.Classified 1628218060554653507 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [73, 179, 349, 569, 627478693] ⟨pr73, pr179, pr349, pr569, pr627478693, trivial⟩ (by decide +kernel)⟩
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr306041 : Nat.Prime 306041 := 
  lucas 13 [2, 2, 2, 5, 7, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr189479 : Nat.Prime 189479 := 
  lucas 11 [2, 211, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr211, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr5320322860427 : Nat.Prime 5320322860427 := 
  lucas 2 [2, 7, 19, 283, 373, 189479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr283, pr373, pr189479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1628236928527940531 : Extra.Classified 1628236928527940531 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [306041, 5320322860427] ⟨pr306041, pr5320322860427, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr51721 : Nat.Prime 51721 := 
  lucas 7 [2, 2, 2, 3, 5, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr10601 : Nat.Prime 10601 := 
  lucas 3 [2, 2, 2, 5, 5, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84809 : Nat.Prime 84809 := 
  lucas 3 [2, 2, 2, 10601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr10617907 : Nat.Prime 10617907 := 
  lucas 2 [2, 3, 13, 197, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr197, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1630105891428599309 : Extra.Classified 1630105891428599309 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 51721, 84809, 10617907] ⟨pr5, pr7, pr51721, pr84809, pr10617907, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr16631 : Nat.Prime 16631 := 
  lucas 19 [2, 5, 1663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr38119951 : Nat.Prime 38119951 := 
  lucas 11 [2, 3, 3, 3, 5, 5, 11, 17, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr11, pr17, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1630363395053509573 : Extra.Classified 1630363395053509573 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [67, 131, 293, 16631, 38119951] ⟨pr67, pr131, pr293, pr16631, pr38119951, trivial⟩ (by decide +kernel)⟩
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr4382561 : Nat.Prime 4382561 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 7, 7, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr6066259 : Nat.Prime 6066259 := 
  lucas 2 [2, 3, 11, 107, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr107, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1631009183455384607 : Extra.Classified 1631009183455384607 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 1979, 4382561, 6066259] ⟨pr31, pr1979, pr4382561, pr6066259, trivial⟩ (by decide +kernel)⟩
theorem pr6121 : Nat.Prime 6121 := by norm_num
theorem pr3079129 : Nat.Prime 3079129 := 
  lucas 19 [2, 2, 2, 3, 13, 71, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr71, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1884734860901 : Nat.Prime 1884734860901 := 
  lucas 2 [2, 2, 5, 5, 6121, 3079129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr6121, pr3079129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7520092094994991 : Nat.Prime 7520092094994991 := 
  lucas 3 [2, 3, 5, 7, 19, 1884734860901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr19, pr1884734860901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1631859984613929431 : Extra.Classified 1631859984613929431 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 31, 7520092094994991] ⟨pr7, pr31, pr7520092094994991, trivial⟩ (by decide +kernel)⟩
theorem pr3319 : Nat.Prime 3319 := by norm_num
theorem pr138561613 : Nat.Prime 138561613 := 
  lucas 5 [2, 2, 3, 7, 7, 71, 3319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr71, pr3319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr4428559 : Nat.Prime 4428559 := 
  lucas 3 [2, 3, 3, 19, 23, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr23, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2454513113222669 : Nat.Prime 2454513113222669 := 
  lucas 2 [2, 2, 4428559, 138561613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4428559, pr138561613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1632251220293074889 : Extra.Classified 1632251220293074889 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 19, 2454513113222669] ⟨pr5, pr7, pr19, pr2454513113222669, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr4643 : Nat.Prime 4643 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr5623 : Nat.Prime 5623 := by norm_num
theorem pr58220543 : Nat.Prime 58220543 := 
  lucas 5 [2, 31, 167, 5623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr167, pr5623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94070657439853 : Nat.Prime 94070657439853 := 
  lucas 2 [2, 2, 3, 29, 4643, 58220543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr4643, pr58220543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1632784401183528553 : Extra.Classified 1632784401183528553 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 1021, 94070657439853] ⟨pr17, pr1021, pr94070657439853, trivial⟩ (by decide +kernel)⟩
theorem pr8863 : Nat.Prime 8863 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr53299 : Nat.Prime 53299 := 
  lucas 2 [2, 3, 3, 3, 3, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr3543530717 : Nat.Prime 3543530717 := 
  lucas 2 [2, 2, 11, 1511, 53299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1511, pr53299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1634667172052589875 : Extra.Classified 1634667172052589875 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [23, 31, 73, 8863, 3543530717] ⟨pr23, pr31, pr73, pr8863, pr3543530717, trivial⟩ (by decide +kernel)⟩
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr102229 : Nat.Prime 102229 := 
  lucas 2 [2, 2, 3, 7, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8761 : Nat.Prime 8761 := by norm_num
theorem pr455573 : Nat.Prime 455573 := 
  lucas 2 [2, 2, 13, 8761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr8761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911147 : Nat.Prime 911147 := 
  lucas 2 [2, 455573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr455573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr9180717173 : Nat.Prime 9180717173 := 
  lucas 2 [2, 2, 11, 229, 911147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr229, pr911147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1635867439036433527 : Extra.Classified 1635867439036433527 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 83, 102229, 9180717173] ⟨pr3, pr7, pr83, pr102229, pr9180717173, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr5791 : Nat.Prime 5791 := by norm_num
theorem pr32869717 : Nat.Prime 32869717 := 
  lucas 2 [2, 2, 3, 11, 43, 5791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr43, pr5791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131478869 : Nat.Prime 131478869 := 
  lucas 2 [2, 2, 32869717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr32869717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr254280132647 : Nat.Prime 254280132647 := 
  lucas 5 [2, 967, 131478869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr967, pr131478869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24410892734113 : Nat.Prime 24410892734113 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 254280132647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr254280132647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1635944798362055017 : Extra.Classified 1635944798362055017 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 89, 251, 24410892734113] ⟨pr3, pr89, pr251, pr24410892734113, trivial⟩ (by decide +kernel)⟩
theorem pr6949 : Nat.Prime 6949 := by norm_num
theorem pr69491 : Nat.Prime 69491 := 
  lucas 2 [2, 5, 6949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr833893 : Nat.Prime 833893 := 
  lucas 5 [2, 2, 3, 69491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr69491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3335573 : Nat.Prime 3335573 := 
  lucas 2 [2, 2, 833893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr833893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr1592821 : Nat.Prime 1592821 := 
  lucas 6 [2, 2, 3, 3, 5, 8849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr8849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3249354841 : Nat.Prime 3249354841 := 
  lucas 11 [2, 2, 2, 3, 5, 17, 1592821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17, pr1592821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1636607501533894891 : Extra.Classified 1636607501533894891 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [151, 3335573, 3249354841] ⟨pr151, pr3335573, pr3249354841, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr2923313 : Nat.Prime 2923313 := 
  lucas 3 [2, 2, 2, 2, 7, 43, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr43, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5846627 : Nat.Prime 5846627 := 
  lucas 2 [2, 2923313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2923313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr238492685270501 : Nat.Prime 238492685270501 := 
  lucas 2 [2, 2, 5, 5, 5, 17, 4799, 5846627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr17, pr4799, pr5846627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1637252284381989367 : Extra.Classified 1637252284381989367 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 1373, 238492685270501] ⟨pr5, pr1373, pr238492685270501, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1621442547575493871, 1622766610610896585, 1622873526946336739, 1622892679617501821, 1624343179817436527, 1624851014490196789, 1625087252678661571, 1625180663446987133, 1625296800841409459, 1625860420997350421, 1626523769797550723, 1628218060554653507, 1628236928527940531, 1630105891428599309, 1630363395053509573, 1631009183455384607, 1631859984613929431, 1632251220293074889, 1632784401183528553, 1634667172052589875, 1635867439036433527, 1635944798362055017, 1636607501533894891, 1637252284381989367]
theorem checked : Safe Extra.Classified entries :=
  cons item1621442547575493871 (
  cons item1622766610610896585 (
  cons item1622873526946336739 (
  cons item1622892679617501821 (
  cons item1624343179817436527 (
  cons item1624851014490196789 (
  cons item1625087252678661571 (
  cons item1625180663446987133 (
  cons item1625296800841409459 (
  cons item1625860420997350421 (
  cons item1626523769797550723 (
  cons item1628218060554653507 (
  cons item1628236928527940531 (
  cons item1630105891428599309 (
  cons item1630363395053509573 (
  cons item1631009183455384607 (
  cons item1631859984613929431 (
  cons item1632251220293074889 (
  cons item1632784401183528553 (
  cons item1634667172052589875 (
  cons item1635867439036433527 (
  cons item1635944798362055017 (
  cons item1636607501533894891 (
  cons item1637252284381989367 (nil))))))))))))))))))))))))
end Sieve.Check15b96
