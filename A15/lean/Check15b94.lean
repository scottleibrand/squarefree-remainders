import Extra
namespace Sieve.Check15b94
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13217 : Nat.Prime 13217 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr446333 : Nat.Prime 446333 := 
  lucas 2 [2, 2, 241, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr241, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31186339066806073 : Nat.Prime 31186339066806073 := 
  lucas 7 [2, 2, 2, 3, 167, 1319, 13217, 446333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr167, pr1319, pr13217, pr446333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1590503292407109739 : Extra.Classified 1590503292407109739 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 31186339066806073] ⟨pr3, pr17, pr31186339066806073, trivial⟩ (by decide +kernel)⟩
theorem pr9059 : Nat.Prime 9059 := by norm_num
theorem pr289889 : Nat.Prime 289889 := 
  lucas 3 [2, 2, 2, 2, 2, 9059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr9059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr167597 : Nat.Prime 167597 := 
  lucas 2 [2, 2, 11, 13, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11526986467 : Nat.Prime 11526986467 := 
  lucas 3 [2, 3, 3, 3821, 167597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3821, pr167597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46107945869 : Nat.Prime 46107945869 := 
  lucas 2 [2, 2, 11526986467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11526986467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1590576172082208427 : Extra.Classified 1590576172082208427 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 17, 289889, 46107945869] ⟨pr7, pr17, pr289889, pr46107945869, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr31183 : Nat.Prime 31183 := 
  lucas 3 [2, 3, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14157083 : Nat.Prime 14157083 := 
  lucas 2 [2, 227, 31183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr31183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7873 : Nat.Prime 7873 := by norm_num
theorem pr409397 : Nat.Prime 409397 := 
  lucas 2 [2, 2, 13, 7873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr7873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr2119857667 : Nat.Prime 2119857667 := 
  lucas 2 [2, 3, 863, 409397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr863, pr409397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1590583049814985157 : Extra.Classified 1590583049814985157 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [53, 14157083, 2119857667] ⟨pr53, pr14157083, pr2119857667, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr12703 : Nat.Prime 12703 := 
  lucas 3 [2, 3, 29, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4115773 : Nat.Prime 4115773 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 12703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr12703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr31935767 : Nat.Prime 31935767 := 
  lucas 5 [2, 31, 149, 3457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr149, pr3457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr262880735105783 : Nat.Prime 262880735105783 := 
  lucas 5 [2, 4115773, 31935767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4115773, pr31935767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1591742851065516073 : Extra.Classified 1591742851065516073 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 173, 262880735105783] ⟨pr5, pr7, pr173, pr262880735105783, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr14759 : Nat.Prime 14759 := 
  lucas 17 [2, 47, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177109 : Nat.Prime 177109 := 
  lucas 2 [2, 2, 3, 14759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr14759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr708437 : Nat.Prime 708437 := 
  lucas 2 [2, 2, 177109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr177109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr321903661 : Nat.Prime 321903661 := 
  lucas 6 [2, 2, 3, 5, 13, 311, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr311, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1593374617184456891 : Extra.Classified 1593374617184456891 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 17, 137, 708437, 321903661] ⟨pr3, pr17, pr137, pr708437, pr321903661, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr16421 : Nat.Prime 16421 := 
  lucas 2 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32843 : Nat.Prime 32843 := 
  lucas 2 [2, 16421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7026759851 : Nat.Prime 7026759851 := 
  lucas 2 [2, 5, 5, 11, 389, 32843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr11, pr389, pr32843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1593597018570453283 : Extra.Classified 1593597018570453283 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 41, 521, 3539, 7026759851] ⟨pr3, pr41, pr521, pr3539, pr7026759851, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23789 : Nat.Prime 23789 := 
  lucas 2 [2, 2, 19, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3901397 : Nat.Prime 3901397 := 
  lucas 2 [2, 2, 41, 23789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr23789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr502769 : Nat.Prime 502769 := 
  lucas 3 [2, 2, 2, 2, 7, 67, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr67, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39215983 : Nat.Prime 39215983 := 
  lucas 3 [2, 3, 13, 502769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr502769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr627455729 : Nat.Prime 627455729 := 
  lucas 3 [2, 2, 2, 2, 39215983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr39215983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1593617988088471927 : Extra.Classified 1593617988088471927 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 3901397, 627455729] ⟨pr3, pr7, pr31, pr3901397, pr627455729, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr14489 : Nat.Prime 14489 := 
  lucas 3 [2, 2, 2, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28979 : Nat.Prime 28979 := 
  lucas 2 [2, 14489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr14717 : Nat.Prime 14717 := 
  lucas 2 [2, 2, 13, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2560759 : Nat.Prime 2560759 := 
  lucas 3 [2, 3, 29, 14717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr14717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6326103622480129 : Nat.Prime 6326103622480129 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 37, 28979, 2560759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr37, pr28979, pr2560759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr531392704288330837 : Nat.Prime 531392704288330837 := 
  lucas 5 [2, 2, 3, 7, 6326103622480129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr6326103622480129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1594178112864993023 : Extra.Classified 1594178112864993023 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 531392704288330837] ⟨pr3, pr531392704288330837, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr15161 : Nat.Prime 15161 := 
  lucas 3 [2, 2, 2, 5, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4889 : Nat.Prime 4889 := by norm_num
theorem pr528013 : Nat.Prime 528013 := 
  lucas 2 [2, 2, 3, 3, 3, 4889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr4889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54601 : Nat.Prime 54601 := 
  lucas 22 [2, 2, 2, 3, 5, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr873617 : Nat.Prime 873617 := 
  lucas 3 [2, 2, 2, 2, 54601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr54601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105172098328789 : Nat.Prime 105172098328789 := 
  lucas 2 [2, 2, 3, 19, 528013, 873617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr528013, pr873617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1594514182762772077 : Extra.Classified 1594514182762772077 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [15161, 105172098328789] ⟨pr15161, pr105172098328789, trivial⟩ (by decide +kernel)⟩
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr14723 : Nat.Prime 14723 := 
  lucas 2 [2, 17, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294461 : Nat.Prime 294461 := 
  lucas 2 [2, 2, 5, 14723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr14723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr1211381 : Nat.Prime 1211381 := 
  lucas 2 [2, 2, 5, 37, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr4470743 : Nat.Prime 4470743 := 
  lucas 5 [2, 719, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr719, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1594733970479526391 : Extra.Classified 1594733970479526391 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [294461, 1211381, 4470743] ⟨pr294461, pr1211381, pr4470743, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr8707 : Nat.Prime 8707 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr14221 : Nat.Prime 14221 := 
  lucas 2 [2, 2, 3, 3, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11746547 : Nat.Prime 11746547 := 
  lucas 2 [2, 7, 59, 14221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr14221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr368677124143 : Nat.Prime 368677124143 := 
  lucas 3 [2, 3, 5231, 11746547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5231, pr11746547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1595405644796811229 : Extra.Classified 1595405644796811229 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 71, 8707, 368677124143] ⟨pr7, pr71, pr8707, pr368677124143, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr316241 : Nat.Prime 316241 := 
  lucas 3 [2, 2, 2, 2, 5, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr145438207 : Nat.Prime 145438207 := 
  lucas 3 [2, 3, 157, 181, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr181, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1595469354725862191 : Extra.Classified 1595469354725862191 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 373, 316241, 145438207] ⟨pr3, pr31, pr373, pr316241, pr145438207, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr4967 : Nat.Prime 4967 := by norm_num
theorem pr29803 : Nat.Prime 29803 := 
  lucas 7 [2, 3, 4967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr178819 : Nat.Prime 178819 := 
  lucas 2 [2, 3, 29803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56123058427 : Nat.Prime 56123058427 := 
  lucas 3 [2, 3, 17, 17, 181, 178819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr181, pr178819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7352681884521271 : Nat.Prime 7352681884521271 := 
  lucas 7 [2, 3, 5, 11, 397, 56123058427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr397, pr56123058427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1595531968941132191 : Extra.Classified 1595531968941132191 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 31, 7352681884521271] ⟨pr7, pr31, pr7352681884521271, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr25453 : Nat.Prime 25453 := 
  lucas 2 [2, 2, 3, 3, 7, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr711818599 : Nat.Prime 711818599 := 
  lucas 3 [2, 3, 59, 79, 25453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr79, pr25453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr2242732033 : Nat.Prime 2242732033 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 19, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1596418373662482791 : Extra.Classified 1596418373662482791 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [711818599, 2242732033] ⟨pr711818599, pr2242732033, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr10501 : Nat.Prime 10501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126013 : Nat.Prime 126013 := 
  lucas 6 [2, 2, 3, 10501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr10501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27974887 : Nat.Prime 27974887 := 
  lucas 3 [2, 3, 37, 126013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr126013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14794807 : Nat.Prime 14794807 := 
  lucas 3 [2, 3, 13, 19, 67, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19, pr67, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147948071 : Nat.Prime 147948071 := 
  lucas 13 [2, 5, 14794807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr14794807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295896143 : Nat.Prime 295896143 := 
  lucas 5 [2, 147948071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr147948071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1597588604683042441 : Extra.Classified 1597588604683042441 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [193, 27974887, 295896143] ⟨pr193, pr27974887, pr295896143, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr6217 : Nat.Prime 6217 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr40691221 : Nat.Prime 40691221 := 
  lucas 2 [2, 2, 3, 5, 31, 131, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr131, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1598232037859524757 : Extra.Classified 1598232037859524757 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 43, 139, 151, 6217, 40691221] ⟨pr7, pr43, pr139, pr151, pr6217, pr40691221, trivial⟩ (by decide +kernel)⟩
theorem pr100193 : Nat.Prime 100193 := 
  lucas 3 [2, 2, 2, 2, 2, 31, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr31, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr9377 : Nat.Prime 9377 := by norm_num
theorem pr5007319 : Nat.Prime 5007319 := 
  lucas 3 [2, 3, 89, 9377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr9377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30704880109 : Nat.Prime 30704880109 := 
  lucas 2 [2, 2, 3, 7, 73, 5007319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr73, pr5007319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122819520437 : Nat.Prime 122819520437 := 
  lucas 2 [2, 2, 30704880109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr30704880109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3193307531363 : Nat.Prime 3193307531363 := 
  lucas 2 [2, 13, 122819520437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr122819520437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1599735307449265303 : Extra.Classified 1599735307449265303 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 100193, 3193307531363] ⟨pr5, pr100193, pr3193307531363, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr159463 : Nat.Prime 159463 := 
  lucas 3 [2, 3, 3, 3, 2953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr9825222170017 : Nat.Prime 9825222170017 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 3, 3, 3, 11, 2161, 159463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr11, pr2161, pr159463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1599968653832080379 : Extra.Classified 1599968653832080379 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 31, 103, 9825222170017] ⟨pr3, pr17, pr31, pr103, pr9825222170017, trivial⟩ (by decide +kernel)⟩
theorem pr12041 : Nat.Prime 12041 := 
  lucas 3 [2, 2, 2, 5, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr10313 : Nat.Prime 10313 := 
  lucas 3 [2, 2, 2, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61879 : Nat.Prime 61879 := 
  lucas 3 [2, 3, 10313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2015173171651 : Nat.Prime 2015173171651 := 
  lucas 10 [2, 3, 5, 5, 199, 1091, 61879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr199, pr1091, pr61879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12091039029907 : Nat.Prime 12091039029907 := 
  lucas 5 [2, 3, 2015173171651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2015173171651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1601470210550212073 : Extra.Classified 1601470210550212073 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 12041, 12091039029907] ⟨pr11, pr12041, pr12091039029907, trivial⟩ (by decide +kernel)⟩
theorem pr42461 : Nat.Prime 42461 := 
  lucas 2 [2, 2, 5, 11, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38611 : Nat.Prime 38611 := 
  lucas 3 [2, 3, 3, 3, 5, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr9049979254393733 : Nat.Prime 9049979254393733 := 
  lucas 2 [2, 2, 23, 29, 2069, 38611, 42461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr29, pr2069, pr38611, pr42461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1601846328027690749 : Extra.Classified 1601846328027690749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 59, 9049979254393733] ⟨pr3, pr59, pr9049979254393733, trivial⟩ (by decide +kernel)⟩
theorem pr123821 : Nat.Prime 123821 := 
  lucas 2 [2, 2, 5, 41, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8629 : Nat.Prime 8629 := by norm_num
theorem pr621289 : Nat.Prime 621289 := 
  lucas 13 [2, 2, 2, 3, 3, 8629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr8629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr359017 : Nat.Prime 359017 := 
  lucas 10 [2, 2, 2, 3, 7, 2137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr2137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20822987 : Nat.Prime 20822987 := 
  lucas 2 [2, 29, 359017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr359017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1601883763904274887 : Extra.Classified 1601883763904274887 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [123821, 621289, 20822987] ⟨pr123821, pr621289, pr20822987, trivial⟩ (by decide +kernel)⟩
theorem pr49939 : Nat.Prime 49939 := 
  lucas 7 [2, 3, 7, 29, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr29, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6779 : Nat.Prime 6779 := by norm_num
theorem pr10900633 : Nat.Prime 10900633 := 
  lucas 5 [2, 2, 2, 3, 67, 6779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr67, pr6779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3182984837 : Nat.Prime 3182984837 := 
  lucas 2 [2, 2, 73, 10900633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr10900633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11444765743795897 : Nat.Prime 11444765743795897 := 
  lucas 5 [2, 2, 2, 3, 3, 49939, 3182984837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr49939, pr3182984837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45779062975183589 : Nat.Prime 45779062975183589 := 
  lucas 2 [2, 2, 11444765743795897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11444765743795897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1602267204131426639 : Extra.Classified 1602267204131426639 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 7, 45779062975183589] ⟨pr5, pr7, pr45779062975183589, trivial⟩ (by decide +kernel)⟩
theorem pr19751 : Nat.Prime 19751 := 
  lucas 7 [2, 5, 5, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39503 : Nat.Prime 39503 := 
  lucas 5 [2, 19751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr553043 : Nat.Prime 553043 := 
  lucas 2 [2, 7, 39503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr39503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1106087 : Nat.Prime 1106087 := 
  lucas 5 [2, 553043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr553043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47681 : Nat.Prime 47681 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr357607501 : Nat.Prime 357607501 := 
  lucas 7 [2, 2, 3, 5, 5, 5, 5, 47681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr47681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1603143917256153127 : Extra.Classified 1603143917256153127 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 193, 1106087, 357607501] ⟨pr3, pr7, pr193, pr1106087, pr357607501, trivial⟩ (by decide +kernel)⟩
theorem pr4133 : Nat.Prime 4133 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr226943 : Nat.Prime 226943 := 
  lucas 5 [2, 233, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr55148921 : Nat.Prime 55148921 := 
  lucas 3 [2, 2, 2, 5, 503, 2741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr503, pr2741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1603544108422541917 : Extra.Classified 1603544108422541917 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 4133, 226943, 55148921] ⟨pr31, pr4133, pr226943, pr55148921, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1590503292407109739, 1590576172082208427, 1590583049814985157, 1591742851065516073, 1593374617184456891, 1593597018570453283, 1593617988088471927, 1594178112864993023, 1594514182762772077, 1594733970479526391, 1595405644796811229, 1595469354725862191, 1595531968941132191, 1596418373662482791, 1597588604683042441, 1598232037859524757, 1599735307449265303, 1599968653832080379, 1601470210550212073, 1601846328027690749, 1601883763904274887, 1602267204131426639, 1603143917256153127, 1603544108422541917]
theorem checked : Safe Extra.Classified entries :=
  cons item1590503292407109739 (
  cons item1590576172082208427 (
  cons item1590583049814985157 (
  cons item1591742851065516073 (
  cons item1593374617184456891 (
  cons item1593597018570453283 (
  cons item1593617988088471927 (
  cons item1594178112864993023 (
  cons item1594514182762772077 (
  cons item1594733970479526391 (
  cons item1595405644796811229 (
  cons item1595469354725862191 (
  cons item1595531968941132191 (
  cons item1596418373662482791 (
  cons item1597588604683042441 (
  cons item1598232037859524757 (
  cons item1599735307449265303 (
  cons item1599968653832080379 (
  cons item1601470210550212073 (
  cons item1601846328027690749 (
  cons item1601883763904274887 (
  cons item1602267204131426639 (
  cons item1603143917256153127 (
  cons item1603544108422541917 (nil))))))))))))))))))))))))
end Sieve.Check15b94
