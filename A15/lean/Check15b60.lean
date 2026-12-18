import Extra
namespace Sieve.Check15b60
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr254021 : Nat.Prime 254021 := 
  lucas 2 [2, 2, 5, 13, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr26209 : Nat.Prime 26209 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr102570598877 : Nat.Prime 102570598877 := 
  lucas 2 [2, 2, 31, 37, 853, 26209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr37, pr853, pr26209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1435988384279 : Nat.Prime 1435988384279 := 
  lucas 7 [2, 7, 102570598877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr102570598877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1094313616088807641 : Extra.Classified 1094313616088807641 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 254021, 1435988384279] ⟨pr3, pr254021, pr1435988384279, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr165541 : Nat.Prime 165541 := 
  lucas 6 [2, 2, 3, 5, 31, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr20618753 : Nat.Prime 20618753 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 11, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr11, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1095458370717283787 : Extra.Classified 1095458370717283787 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 29, 31, 165541, 20618753] ⟨pr3, pr7, pr17, pr29, pr31, pr165541, pr20618753, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr1426627 : Nat.Prime 1426627 := 
  lucas 3 [2, 3, 3, 3, 29, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr29, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4211 : Nat.Prime 4211 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr18733602031 : Nat.Prime 18733602031 := 
  lucas 6 [2, 3, 5, 11, 13, 17, 61, 4211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr13, pr17, pr61, pr4211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1095760361051856949 : Extra.Classified 1095760361051856949 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [41, 1426627, 18733602031] ⟨pr41, pr1426627, pr18733602031, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr416531 : Nat.Prime 416531 := 
  lucas 2 [2, 5, 23, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr251827201 : Nat.Prime 251827201 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1095825903226609759 : Extra.Classified 1095825903226609759 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [31, 337, 416531, 251827201] ⟨pr31, pr337, pr416531, pr251827201, trivial⟩ (by decide +kernel)⟩
theorem pr9257 : Nat.Prime 9257 := by norm_num
theorem pr166627 : Nat.Prime 166627 := 
  lucas 2 [2, 3, 3, 9257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr9257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6665081 : Nat.Prime 6665081 := 
  lucas 3 [2, 2, 2, 5, 166627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr166627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr368153 : Nat.Prime 368153 := 
  lucas 3 [2, 2, 2, 17, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr54823872149 : Nat.Prime 54823872149 := 
  lucas 2 [2, 2, 59, 631, 368153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr631, pr368153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1096216645820187271 : Extra.Classified 1096216645820187271 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 6665081, 54823872149] ⟨pr3, pr6665081, pr54823872149, trivial⟩ (by decide +kernel)⟩
theorem pr7541 : Nat.Prime 7541 := by norm_num
theorem pr15083 : Nat.Prime 15083 := 
  lucas 2 [2, 7541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr5077 : Nat.Prime 5077 := by norm_num
theorem pr639703 : Nat.Prime 639703 := 
  lucas 3 [2, 3, 3, 7, 5077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr5077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr846966773 : Nat.Prime 846966773 := 
  lucas 2 [2, 2, 331, 639703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr331, pr639703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr4278876137197 : Nat.Prime 4278876137197 := 
  lucas 2 [2, 2, 3, 421, 846966773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr421, pr846966773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1097150909214820223 : Extra.Classified 1097150909214820223 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [17, 15083, 4278876137197] ⟨pr17, pr15083, pr4278876137197, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr693487 : Nat.Prime 693487 := 
  lucas 3 [2, 3, 3, 59, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4625558291 : Nat.Prime 4625558291 := 
  lucas 2 [2, 5, 23, 29, 693487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr29, pr693487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7937458027357 : Nat.Prime 7937458027357 := 
  lucas 5 [2, 2, 3, 11, 13, 4625558291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr4625558291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1098187005374981831 : Extra.Classified 1098187005374981831 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 59, 67, 7937458027357] ⟨pr5, pr7, pr59, pr67, pr7937458027357, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr9857 : Nat.Prime 9857 := by norm_num
theorem pr78857 : Nat.Prime 78857 := 
  lucas 3 [2, 2, 2, 9857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr2879 : Nat.Prime 2879 := by norm_num
theorem pr5654357 : Nat.Prime 5654357 := 
  lucas 2 [2, 2, 491, 2879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr491, pr2879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1100269609890302657 : Extra.Classified 1100269609890302657 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 71, 331, 78857, 5654357] ⟨pr3, pr5, pr7, pr71, pr331, pr78857, pr5654357, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr1618241 : Nat.Prime 1618241 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 13, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr13, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42074267 : Nat.Prime 42074267 := 
  lucas 2 [2, 13, 1618241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1618241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr86011 : Nat.Prime 86011 := 
  lucas 7 [2, 3, 5, 47, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr131424809 : Nat.Prime 131424809 := 
  lucas 3 [2, 2, 2, 191, 86011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr191, pr86011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1100390898353726981 : Extra.Classified 1100390898353726981 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [199, 42074267, 131424809] ⟨pr199, pr42074267, pr131424809, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1402847 : Nat.Prime 1402847 := 
  lucas 5 [2, 19, 19, 29, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr29, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr8527 : Nat.Prime 8527 := by norm_num
theorem pr47870579 : Nat.Prime 47870579 := 
  lucas 6 [2, 7, 401, 8527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr401, pr8527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr784981754443 : Nat.Prime 784981754443 := 
  lucas 5 [2, 3, 3, 911, 47870579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr911, pr47870579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1101209299275099253 : Extra.Classified 1101209299275099253 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1402847, 784981754443] ⟨pr1402847, pr784981754443, trivial⟩ (by decide +kernel)⟩
theorem pr5051 : Nat.Prime 5051 := by norm_num
theorem pr10103 : Nat.Prime 10103 := 
  lucas 5 [2, 5051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr34061 : Nat.Prime 34061 := 
  lucas 2 [2, 2, 5, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204367 : Nat.Prime 204367 := 
  lucas 5 [2, 3, 34061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr34061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr177821087 : Nat.Prime 177821087 := 
  lucas 5 [2, 419, 443, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr419, pr443, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1101452158092735157 : Extra.Classified 1101452158092735157 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 10103, 204367, 177821087] ⟨pr3, pr10103, pr204367, pr177821087, trivial⟩ (by decide +kernel)⟩
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr2490023 : Nat.Prime 2490023 := 
  lucas 5 [2, 769, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr769, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr8768327 : Nat.Prime 8768327 := 
  lucas 5 [2, 7, 257, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr257, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1101950296285666423 : Extra.Classified 1101950296285666423 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [41, 1231, 2490023, 8768327] ⟨pr41, pr1231, pr2490023, pr8768327, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr255125809 : Nat.Prime 255125809 := 
  lucas 41 [2, 2, 2, 2, 3, 3, 3, 7, 239, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr239, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6599 : Nat.Prime 6599 := by norm_num
theorem pr13468601708729 : Nat.Prime 13468601708729 := 
  lucas 3 [2, 2, 2, 6599, 255125809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr6599, pr255125809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1102203020833845907 : Extra.Classified 1102203020833845907 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 13, 1259, 13468601708729] ⟨pr5, pr13, pr1259, pr13468601708729, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr23087 : Nat.Prime 23087 := 
  lucas 5 [2, 7, 17, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10850891 : Nat.Prime 10850891 := 
  lucas 2 [2, 5, 47, 23087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr23087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr282123167 : Nat.Prime 282123167 := 
  lucas 5 [2, 13, 10850891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr10850891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5309 : Nat.Prime 5309 := by norm_num
theorem pr254833 : Nat.Prime 254833 := 
  lucas 7 [2, 2, 2, 2, 3, 5309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1302706297 : Nat.Prime 1302706297 := 
  lucas 5 [2, 2, 2, 3, 3, 71, 254833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71, pr254833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1102570878541448821 : Extra.Classified 1102570878541448821 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 282123167, 1302706297] ⟨pr3, pr282123167, pr1302706297, trivial⟩ (by decide +kernel)⟩
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr289669 : Nat.Prime 289669 := 
  lucas 2 [2, 2, 3, 101, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr101, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr110528420993 : Nat.Prime 110528420993 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 11, 271, 289669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr271, pr289669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr9505444205399 : Nat.Prime 9505444205399 := 
  lucas 7 [2, 43, 110528420993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr110528420993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1104123882566533691 : Extra.Classified 1104123882566533691 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 1249, 9505444205399] ⟨pr3, pr31, pr1249, pr9505444205399, trivial⟩ (by decide +kernel)⟩
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr15401 : Nat.Prime 15401 := 
  lucas 6 [2, 2, 2, 5, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30803 : Nat.Prime 30803 := 
  lucas 2 [2, 15401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3336833 : Nat.Prime 3336833 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 131, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr131, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17084584961 : Nat.Prime 17084584961 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 3336833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr3336833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1104612331692180649 : Extra.Classified 1104612331692180649 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2099, 30803, 17084584961] ⟨pr2099, pr30803, pr17084584961, trivial⟩ (by decide +kernel)⟩
theorem pr4894289 : Nat.Prime 4894289 := 
  lucas 6 [2, 2, 2, 2, 7, 89, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr89, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr4969 : Nat.Prime 4969 := by norm_num
theorem pr60244157 : Nat.Prime 60244157 := 
  lucas 2 [2, 2, 7, 433, 4969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr433, pr4969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1104811624002894727 : Extra.Classified 1104811624002894727 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 1249, 4894289, 60244157] ⟨pr3, pr1249, pr4894289, pr60244157, trivial⟩ (by decide +kernel)⟩
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr4349 : Nat.Prime 4349 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr3761741 : Nat.Prime 3761741 := 
  lucas 2 [2, 2, 5, 127, 1481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr127, pr1481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1587454703 : Nat.Prime 1587454703 := 
  lucas 5 [2, 211, 3761741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr211, pr3761741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95247282181 : Nat.Prime 95247282181 := 
  lucas 2 [2, 2, 3, 5, 1587454703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1587454703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1106409479078006527 : Extra.Classified 1106409479078006527 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [2671, 4349, 95247282181] ⟨pr2671, pr4349, pr95247282181, trivial⟩ (by decide +kernel)⟩
theorem pr19891 : Nat.Prime 19891 := 
  lucas 2 [2, 3, 3, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9070297 : Nat.Prime 9070297 := 
  lucas 5 [2, 2, 2, 3, 19, 19891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr19891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr1799999 : Nat.Prime 1799999 := 
  lucas 11 [2, 397, 2267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr397, pr2267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24422386433 : Nat.Prime 24422386433 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 53, 1799999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr53, pr1799999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1107591491980403021 : Extra.Classified 1107591491980403021 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 9070297, 24422386433] ⟨pr5, pr9070297, pr24422386433, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr21647 : Nat.Prime 21647 := 
  lucas 5 [2, 79, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr451643009 : Nat.Prime 451643009 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 163, 21647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr163, pr21647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236660936717 : Nat.Prime 236660936717 := 
  lucas 2 [2, 2, 131, 451643009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr131, pr451643009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1893287493737 : Nat.Prime 1893287493737 := 
  lucas 3 [2, 2, 2, 236660936717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr236660936717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1108124130496823491 : Extra.Classified 1108124130496823491 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 47, 593, 1893287493737] ⟨pr3, pr7, pr47, pr593, pr1893287493737, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr137131 : Nat.Prime 137131 := 
  lucas 3 [2, 3, 5, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155232293 : Nat.Prime 155232293 := 
  lucas 2 [2, 2, 283, 137131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr283, pr137131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr931393759 : Nat.Prime 931393759 := 
  lucas 3 [2, 3, 155232293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr155232293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67060350649 : Nat.Prime 67060350649 := 
  lucas 7 [2, 2, 2, 3, 3, 931393759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr931393759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100918451088173611 : Nat.Prime 100918451088173611 := 
  lucas 2 [2, 3, 3, 5, 23, 727, 67060350649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr23, pr727, pr67060350649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1110102961969909849 : Extra.Classified 1110102961969909849 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [11, 100918451088173611] ⟨pr11, pr100918451088173611, trivial⟩ (by decide +kernel)⟩
theorem pr15601 : Nat.Prime 15601 := 
  lucas 23 [2, 2, 2, 2, 3, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93607 : Nat.Prime 93607 := 
  lucas 3 [2, 3, 15601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr15601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1389851 : Nat.Prime 1389851 := 
  lucas 2 [2, 5, 5, 7, 11, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr11, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2779703 : Nat.Prime 2779703 := 
  lucas 5 [2, 1389851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1389851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683806939 : Nat.Prime 683806939 := 
  lucas 2 [2, 3, 41, 2779703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr2779703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2688382877836867 : Nat.Prime 2688382877836867 := 
  lucas 3 [2, 3, 7, 93607, 683806939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr93607, pr683806939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1110302128546626199 : Extra.Classified 1110302128546626199 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 59, 2688382877836867] ⟨pr7, pr59, pr2688382877836867, trivial⟩ (by decide +kernel)⟩
theorem pr30169 : Nat.Prime 30169 := 
  lucas 7 [2, 2, 2, 3, 3, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr4873541741 : Nat.Prime 4873541741 := 
  lucas 2 [2, 2, 5, 43, 2239, 2531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr43, pr2239, pr2531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350895005353 : Nat.Prime 350895005353 := 
  lucas 10 [2, 2, 2, 3, 3, 4873541741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr4873541741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1111545898731941033 : Extra.Classified 1111545898731941033 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 30169, 350895005353] ⟨pr3, pr5, pr7, pr30169, pr350895005353, trivial⟩ (by decide +kernel)⟩
theorem pr4649 : Nat.Prime 4649 := by norm_num
theorem pr529987 : Nat.Prime 529987 := 
  lucas 2 [2, 3, 19, 4649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr4649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr243794021 : Nat.Prime 243794021 := 
  lucas 2 [2, 2, 5, 23, 529987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr529987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487588043 : Nat.Prime 487588043 := 
  lucas 2 [2, 243794021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr243794021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr5939981 : Nat.Prime 5939981 := 
  lucas 2 [2, 2, 5, 23, 37, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr37, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11879963 : Nat.Prime 11879963 := 
  lucas 2 [2, 5939981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5939981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr380158817 : Nat.Prime 380158817 := 
  lucas 3 [2, 2, 2, 2, 2, 11879963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11879963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2280952903 : Nat.Prime 2280952903 := 
  lucas 3 [2, 3, 380158817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr380158817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1112165362148940877 : Extra.Classified 1112165362148940877 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [487588043, 2280952903] ⟨pr487588043, pr2280952903, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1094313616088807641, 1095458370717283787, 1095760361051856949, 1095825903226609759, 1096216645820187271, 1097150909214820223, 1098187005374981831, 1100269609890302657, 1100390898353726981, 1101209299275099253, 1101452158092735157, 1101950296285666423, 1102203020833845907, 1102570878541448821, 1104123882566533691, 1104612331692180649, 1104811624002894727, 1106409479078006527, 1107591491980403021, 1108124130496823491, 1110102961969909849, 1110302128546626199, 1111545898731941033, 1112165362148940877]
theorem checked : Safe Extra.Classified entries :=
  cons item1094313616088807641 (
  cons item1095458370717283787 (
  cons item1095760361051856949 (
  cons item1095825903226609759 (
  cons item1096216645820187271 (
  cons item1097150909214820223 (
  cons item1098187005374981831 (
  cons item1100269609890302657 (
  cons item1100390898353726981 (
  cons item1101209299275099253 (
  cons item1101452158092735157 (
  cons item1101950296285666423 (
  cons item1102203020833845907 (
  cons item1102570878541448821 (
  cons item1104123882566533691 (
  cons item1104612331692180649 (
  cons item1104811624002894727 (
  cons item1106409479078006527 (
  cons item1107591491980403021 (
  cons item1108124130496823491 (
  cons item1110102961969909849 (
  cons item1110302128546626199 (
  cons item1111545898731941033 (
  cons item1112165362148940877 (nil))))))))))))))))))))))))
end Sieve.Check15b60
