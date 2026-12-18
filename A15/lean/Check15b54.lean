import Extra
namespace Sieve.Check15b54
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr10723 : Nat.Prime 10723 := 
  lucas 2 [2, 3, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr76039 : Nat.Prime 76039 := 
  lucas 12 [2, 3, 19, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr178621 : Nat.Prime 178621 := 
  lucas 10 [2, 2, 3, 5, 13, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5358631 : Nat.Prime 5358631 := 
  lucas 6 [2, 3, 5, 178621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr178621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1018034453045939539 : Extra.Classified 1018034453045939539 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [233, 10723, 76039, 5358631] ⟨pr233, pr10723, pr76039, pr5358631, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr16633 : Nat.Prime 16633 := 
  lucas 15 [2, 2, 2, 3, 3, 3, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12541 : Nat.Prime 12541 := 
  lucas 14 [2, 2, 3, 5, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58406446841 : Nat.Prime 58406446841 := 
  lucas 3 [2, 2, 2, 5, 7, 12541, 16633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr12541, pr16633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5957457577783 : Nat.Prime 5957457577783 := 
  lucas 6 [2, 3, 17, 58406446841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr58406446841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71489490933397 : Nat.Prime 71489490933397 := 
  lucas 2 [2, 2, 3, 5957457577783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5957457577783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1018081840382510773 : Extra.Classified 1018081840382510773 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 47, 101, 71489490933397] ⟨pr3, pr47, pr101, pr71489490933397, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr54583 : Nat.Prime 54583 := 
  lucas 5 [2, 3, 11, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95301919 : Nat.Prime 95301919 := 
  lucas 11 [2, 3, 3, 97, 54583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr54583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10864418767 : Nat.Prime 10864418767 := 
  lucas 3 [2, 3, 19, 95301919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr95301919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr186433426041721 : Nat.Prime 186433426041721 := 
  lucas 21 [2, 2, 2, 3, 5, 11, 13, 10864418767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr13, pr10864418767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr339681702248015663 : Nat.Prime 339681702248015663 := 
  lucas 5 [2, 911, 186433426041721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr911, pr186433426041721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1019045106744049037 : Extra.Classified 1019045106744049037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 339681702248015663] ⟨pr3, pr339681702248015663, trivial⟩ (by decide +kernel)⟩
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr21577 : Nat.Prime 21577 := 
  lucas 5 [2, 2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr23747 : Nat.Prime 23747 := 
  lucas 2 [2, 31, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr642151 : Nat.Prime 642151 := 
  lucas 3 [2, 3, 3, 5, 5, 1427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr1427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1019667443792656079 : Extra.Classified 1019667443792656079 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 1033, 21577, 23747, 642151] ⟨pr3, pr1033, pr21577, pr23747, pr642151, trivial⟩ (by decide +kernel)⟩
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1094519 : Nat.Prime 1094519 := 
  lucas 19 [2, 29, 113, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr113, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr7520189 : Nat.Prime 7520189 := 
  lucas 2 [2, 2, 13, 17, 47, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr47, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15040379 : Nat.Prime 15040379 := 
  lucas 2 [2, 7520189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7520189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1019704463234248171 : Extra.Classified 1019704463234248171 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 8849, 1094519, 15040379] ⟨pr7, pr8849, pr1094519, pr15040379, trivial⟩ (by decide +kernel)⟩
theorem pr5821 : Nat.Prime 5821 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr285763 : Nat.Prime 285763 := 
  lucas 2 [2, 3, 97, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1143053 : Nat.Prime 1143053 := 
  lucas 2 [2, 2, 285763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr285763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701834543 : Nat.Prime 701834543 := 
  lucas 5 [2, 307, 1143053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr307, pr1143053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1403669087 : Nat.Prime 1403669087 := 
  lucas 5 [2, 701834543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr701834543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87650712468629 : Nat.Prime 87650712468629 := 
  lucas 2 [2, 2, 67, 233, 1403669087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr233, pr1403669087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr175301424937259 : Nat.Prime 175301424937259 := 
  lucas 2 [2, 87650712468629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr87650712468629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1020429594559784641 : Extra.Classified 1020429594559784641 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5821, 175301424937259] ⟨pr5821, pr175301424937259, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr48991 : Nat.Prime 48991 := 
  lucas 6 [2, 3, 5, 23, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14593 : Nat.Prime 14593 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr10845108997 : Nat.Prime 10845108997 := 
  lucas 5 [2, 2, 3, 17, 3643, 14593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr3643, pr14593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1020651763689163883 : Extra.Classified 1020651763689163883 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 113, 48991, 10845108997] ⟨pr17, pr113, pr48991, pr10845108997, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr75337 : Nat.Prime 75337 := 
  lucas 5 [2, 2, 2, 3, 43, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr43, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67801 : Nat.Prime 67801 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63054931 : Nat.Prime 63054931 := 
  lucas 3 [2, 3, 5, 31, 67801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr67801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1425110801024101 : Nat.Prime 1425110801024101 := 
  lucas 43 [2, 2, 3, 5, 5, 75337, 63054931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr75337, pr63054931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1021804444334281441 : Extra.Classified 1021804444334281441 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 239, 1425110801024101] ⟨pr3, pr239, pr1425110801024101, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr1037441 : Nat.Prime 1037441 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr102571307 : Nat.Prime 102571307 := 
  lucas 2 [2, 23, 881, 2531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr881, pr2531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1022722649804082649 : Extra.Classified 1022722649804082649 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 1373, 1037441, 102571307] ⟨pr7, pr1373, pr1037441, pr102571307, trivial⟩ (by decide +kernel)⟩
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr106867 : Nat.Prime 106867 := 
  lucas 3 [2, 3, 3, 3, 1979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3159843457 : Nat.Prime 3159843457 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 106867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr106867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11868372024493 : Nat.Prime 11868372024493 := 
  lucas 2 [2, 2, 3, 313, 3159843457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr313, pr3159843457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1022828169442832257 : Extra.Classified 1022828169442832257 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 23, 1249, 11868372024493] ⟨pr3, pr23, pr1249, pr11868372024493, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr48109 : Nat.Prime 48109 := 
  lucas 2 [2, 2, 3, 19, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr14461 : Nat.Prime 14461 := 
  lucas 2 [2, 2, 3, 5, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44525071937 : Nat.Prime 44525071937 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 14461, 48109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr14461, pr48109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr267150431623 : Nat.Prime 267150431623 := 
  lucas 3 [2, 3, 44525071937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr44525071937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1023205120796735237 : Extra.Classified 1023205120796735237 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 257, 2129, 267150431623] ⟨pr7, pr257, pr2129, pr267150431623, trivial⟩ (by decide +kernel)⟩
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr6091 : Nat.Prime 6091 := by norm_num
theorem pr31123 : Nat.Prime 31123 := 
  lucas 3 [2, 3, 3, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr22511 : Nat.Prime 22511 := 
  lucas 11 [2, 5, 2251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136557267667937 : Nat.Prime 136557267667937 := 
  lucas 3 [2, 2, 2, 2, 2, 6091, 22511, 31123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr6091, pr22511, pr31123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1023496721171187817 : Extra.Classified 1023496721171187817 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 1499, 136557267667937] ⟨pr5, pr1499, pr136557267667937, trivial⟩ (by decide +kernel)⟩
theorem pr9323 : Nat.Prime 9323 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr193153 : Nat.Prime 193153 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr113795713 : Nat.Prime 113795713 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19, 1733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr19, pr1733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1024596924004243739 : Extra.Classified 1024596924004243739 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 9323, 193153, 113795713] ⟨pr5, pr9323, pr193153, pr113795713, trivial⟩ (by decide +kernel)⟩
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr3413 : Nat.Prime 3413 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr15451 : Nat.Prime 15451 := 
  lucas 3 [2, 3, 5, 5, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1370177 : Nat.Prime 1370177 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 79, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr79, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1025230086681604267 : Extra.Classified 1025230086681604267 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 2027, 3413, 15451, 1370177] ⟨pr7, pr2027, pr3413, pr15451, pr1370177, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr307711 : Nat.Prime 307711 := 
  lucas 3 [2, 3, 3, 5, 13, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr98411 : Nat.Prime 98411 := 
  lucas 2 [2, 5, 13, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr667077979391 : Nat.Prime 667077979391 := 
  lucas 17 [2, 5, 367, 1847, 98411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr367, pr1847, pr98411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1026336160581921029 : Extra.Classified 1026336160581921029 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 307711, 667077979391] ⟨pr5, pr307711, pr667077979391, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr363677 : Nat.Prime 363677 := 
  lucas 2 [2, 2, 23, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157835819 : Nat.Prime 157835819 := 
  lucas 6 [2, 7, 31, 363677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr363677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr51421 : Nat.Prime 51421 := 
  lucas 2 [2, 2, 3, 5, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr308527 : Nat.Prime 308527 := 
  lucas 3 [2, 3, 51421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr51421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr584359340743357 : Nat.Prime 584359340743357 := 
  lucas 5 [2, 2, 3, 308527, 157835819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr308527, pr157835819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1026719361686078257 : Extra.Classified 1026719361686078257 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 251, 584359340743357] ⟨pr7, pr251, pr584359340743357, trivial⟩ (by decide +kernel)⟩
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr9133 : Nat.Prime 9133 := by norm_num
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr27283 : Nat.Prime 27283 := 
  lucas 5 [2, 3, 4547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3273961 : Nat.Prime 3273961 := 
  lucas 13 [2, 2, 2, 3, 5, 27283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr27283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr248821037 : Nat.Prime 248821037 := 
  lucas 3 [2, 2, 19, 3273961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr3273961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1028023374855511091 : Extra.Classified 1028023374855511091 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 101, 1493, 9133, 248821037] ⟨pr3, pr101, pr1493, pr9133, pr248821037, trivial⟩ (by decide +kernel)⟩
theorem pr6203 : Nat.Prime 6203 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr186149 : Nat.Prime 186149 := 
  lucas 2 [2, 2, 173, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr173, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8935153 : Nat.Prime 8935153 := 
  lucas 5 [2, 2, 2, 2, 3, 186149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr186149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3431098753 : Nat.Prime 3431098753 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 8935153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr8935153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1784171351561 : Nat.Prime 1784171351561 := 
  lucas 6 [2, 2, 2, 5, 13, 3431098753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr3431098753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1029250985117158183 : Extra.Classified 1029250985117158183 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 6203, 1784171351561] ⟨pr3, pr31, pr6203, pr1784171351561, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr792377 : Nat.Prime 792377 := 
  lucas 3 [2, 2, 2, 13, 19, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr19, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8747 : Nat.Prime 8747 := by norm_num
theorem pr65537 : Nat.Prime 65537 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61911231013 : Nat.Prime 61911231013 := 
  lucas 2 [2, 2, 3, 3, 3, 8747, 65537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr8747, pr65537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1030197745424145937 : Extra.Classified 1030197745424145937 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 792377, 61911231013] ⟨pr3, pr7, pr792377, pr61911231013, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr996301 : Nat.Prime 996301 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr36086022221 : Nat.Prime 36086022221 := 
  lucas 3 [2, 2, 5, 1811, 996301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1811, pr996301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr343922525960129231 : Nat.Prime 343922525960129231 := 
  lucas 11 [2, 5, 757, 1259, 36086022221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr757, pr1259, pr36086022221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1031767577880388717 : Extra.Classified 1031767577880388717 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 343922525960129231] ⟨pr3, pr343922525960129231, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr18181 : Nat.Prime 18181 := 
  lucas 2 [2, 2, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19313130871 : Nat.Prime 19313130871 := 
  lucas 3 [2, 3, 3, 5, 11, 29, 37, 18181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr29, pr37, pr18181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr58601 : Nat.Prime 58601 := 
  lucas 3 [2, 2, 2, 5, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2226839 : Nat.Prime 2226839 := 
  lucas 19 [2, 19, 58601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr58601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr344057864285174153 : Nat.Prime 344057864285174153 := 
  lucas 3 [2, 2, 2, 2226839, 19313130871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2226839, pr19313130871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1032173592855523483 : Extra.Classified 1032173592855523483 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 344057864285174153] ⟨pr3, pr344057864285174153, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2969 : Nat.Prime 2969 := by norm_num
theorem pr225329287 : Nat.Prime 225329287 := 
  lucas 6 [2, 3, 7, 13, 139, 2969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr139, pr2969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2253292871 : Nat.Prime 2253292871 := 
  lucas 11 [2, 5, 225329287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr225329287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7559 : Nat.Prime 7559 := by norm_num
theorem pr817566758970673 : Nat.Prime 817566758970673 := 
  lucas 5 [2, 2, 2, 2, 3, 7559, 2253292871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7559, pr2253292871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1032586816579960007 : Extra.Classified 1032586816579960007 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 421, 817566758970673] ⟨pr3, pr421, pr817566758970673, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr8111 : Nat.Prime 8111 := by norm_num
theorem pr16223 : Nat.Prime 16223 := 
  lucas 5 [2, 8111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1849423 : Nat.Prime 1849423 := 
  lucas 3 [2, 3, 19, 16223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr16223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118363073 : Nat.Prime 118363073 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1849423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1849423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35949232531561 : Nat.Prime 35949232531561 := 
  lucas 11 [2, 2, 2, 3, 5, 2531, 118363073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2531, pr118363073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1032929298329342341 : Extra.Classified 1032929298329342341 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [59, 487, 35949232531561] ⟨pr59, pr487, pr35949232531561, trivial⟩ (by decide +kernel)⟩
theorem pr9349 : Nat.Prime 9349 := by norm_num
theorem pr261773 : Nat.Prime 261773 := 
  lucas 2 [2, 2, 7, 9349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr9349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104242469 : Nat.Prime 104242469 := 
  lucas 2 [2, 2, 11, 11, 37, 5821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr37, pr5821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr112790351459 : Nat.Prime 112790351459 := 
  lucas 2 [2, 541, 104242469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr541, pr104242469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1033391403536696437 : Extra.Classified 1033391403536696437 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 261773, 112790351459] ⟨pr5, pr7, pr261773, pr112790351459, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1018034453045939539, 1018081840382510773, 1019045106744049037, 1019667443792656079, 1019704463234248171, 1020429594559784641, 1020651763689163883, 1021804444334281441, 1022722649804082649, 1022828169442832257, 1023205120796735237, 1023496721171187817, 1024596924004243739, 1025230086681604267, 1026336160581921029, 1026719361686078257, 1028023374855511091, 1029250985117158183, 1030197745424145937, 1031767577880388717, 1032173592855523483, 1032586816579960007, 1032929298329342341, 1033391403536696437]
theorem checked : Safe Extra.Classified entries :=
  cons item1018034453045939539 (
  cons item1018081840382510773 (
  cons item1019045106744049037 (
  cons item1019667443792656079 (
  cons item1019704463234248171 (
  cons item1020429594559784641 (
  cons item1020651763689163883 (
  cons item1021804444334281441 (
  cons item1022722649804082649 (
  cons item1022828169442832257 (
  cons item1023205120796735237 (
  cons item1023496721171187817 (
  cons item1024596924004243739 (
  cons item1025230086681604267 (
  cons item1026336160581921029 (
  cons item1026719361686078257 (
  cons item1028023374855511091 (
  cons item1029250985117158183 (
  cons item1030197745424145937 (
  cons item1031767577880388717 (
  cons item1032173592855523483 (
  cons item1032586816579960007 (
  cons item1032929298329342341 (
  cons item1033391403536696437 (nil))))))))))))))))))))))))
end Sieve.Check15b54
