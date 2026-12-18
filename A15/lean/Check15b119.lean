import Extra
namespace Sieve.Check15b119
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr10243 : Nat.Prime 10243 := 
  lucas 7 [2, 3, 3, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr98988353 : Nat.Prime 98988353 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 151, 10243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr151, pr10243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr337566121866481 : Nat.Prime 337566121866481 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 13, 1093, 98988353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr1093, pr98988353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1962946998653587031 : Extra.Classified 1962946998653587031 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 1163, 337566121866481] ⟨pr5, pr1163, pr337566121866481, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr141697 : Nat.Prime 141697 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3967517 : Nat.Prime 3967517 := 
  lucas 2 [2, 2, 7, 141697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr141697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523664633797 : Nat.Prime 523664633797 := 
  lucas 5 [2, 2, 3, 17, 647, 3967517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr647, pr3967517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr654318959929351501 : Nat.Prime 654318959929351501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 7, 7, 17, 523664633797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr7, pr7, pr17, pr523664633797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1962956879788058599 : Extra.Classified 1962956879788058599 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 654318959929351501] ⟨pr3, pr654318959929351501, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr28776977 : Nat.Prime 28776977 := 
  lucas 3 [2, 2, 2, 2, 43, 151, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr151, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr45427 : Nat.Prime 45427 := 
  lucas 3 [2, 3, 67, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr24229 : Nat.Prime 24229 := 
  lucas 2 [2, 2, 3, 3, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63346804534845983 : Nat.Prime 63346804534845983 := 
  lucas 5 [2, 24229, 45427, 28776977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr24229, pr45427, pr28776977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1963750940580227521 : Extra.Classified 1963750940580227521 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 63346804534845983] ⟨pr31, pr63346804534845983, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1133861 : Nat.Prime 1133861 := 
  lucas 2 [2, 2, 5, 7, 7, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2267723 : Nat.Prime 2267723 := 
  lucas 2 [2, 1133861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1133861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr15299279 : Nat.Prime 15299279 := 
  lucas 7 [2, 23, 37, 89, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr37, pr89, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30598559 : Nat.Prime 30598559 := 
  lucas 19 [2, 15299279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15299279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr288666805607 : Nat.Prime 288666805607 := 
  lucas 5 [2, 53, 89, 30598559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr89, pr30598559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1963849063234568591 : Extra.Classified 1963849063234568591 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 2267723, 288666805607] ⟨pr3, pr2267723, pr288666805607, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr14347 : Nat.Prime 14347 := 
  lucas 3 [2, 3, 3, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2295521 : Nat.Prime 2295521 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 14347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr14347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr11317 : Nat.Prime 11317 := 
  lucas 2 [2, 2, 3, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr280552240628529767 : Nat.Prime 280552240628529767 := 
  lucas 5 [2, 13, 13, 89, 359, 11317, 2295521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr89, pr359, pr11317, pr2295521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1963865684399708371 : Extra.Classified 1963865684399708371 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 280552240628529767] ⟨pr7, pr280552240628529767, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr24281 : Nat.Prime 24281 := 
  lucas 3 [2, 2, 2, 5, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr339594067 : Nat.Prime 339594067 := 
  lucas 2 [2, 3, 3, 3, 7, 37, 24281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr37, pr24281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr1156863017 : Nat.Prime 1156863017 := 
  lucas 3 [2, 2, 2, 23, 37, 251, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr37, pr251, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1964319084524604791 : Extra.Classified 1964319084524604791 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 339594067, 1156863017] ⟨pr5, pr339594067, pr1156863017, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1803179431 : Nat.Prime 1803179431 := 
  lucas 6 [2, 3, 3, 5, 13, 191, 8069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr191, pr8069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr238019684893 : Nat.Prime 238019684893 := 
  lucas 2 [2, 2, 3, 11, 1803179431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1803179431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19993653531013 : Nat.Prime 19993653531013 := 
  lucas 2 [2, 2, 3, 7, 238019684893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr238019684893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr1964856307106771563 : Nat.Prime 1964856307106771563 := 
  lucas 2 [2, 3, 11, 1489, 19993653531013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1489, pr19993653531013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1964856307106772587 : Extra.Classified 1964856307106772587 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1964856307106771563] ⟨pr1964856307106771563, trivial⟩ (by decide +kernel)⟩
theorem pr6491 : Nat.Prime 6491 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1461659 : Nat.Prime 1461659 := 
  lucas 2 [2, 11, 29, 29, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr29, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6221 : Nat.Prime 6221 := by norm_num
theorem pr1866301 : Nat.Prime 1866301 := 
  lucas 10 [2, 2, 3, 5, 5, 6221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr6221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1965451546140813371 : Extra.Classified 1965451546140813371 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 37, 6491, 1461659, 1866301] ⟨pr3, pr37, pr6491, pr1461659, pr1866301, trivial⟩ (by decide +kernel)⟩
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr12011 : Nat.Prime 12011 := 
  lucas 2 [2, 5, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr211283 : Nat.Prime 211283 := 
  lucas 2 [2, 149, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr149, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6301 : Nat.Prime 6301 := by norm_num
theorem pr2662588367 : Nat.Prime 2662588367 := 
  lucas 5 [2, 6301, 211283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6301, pr211283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr2337752586227 : Nat.Prime 2337752586227 := 
  lucas 2 [2, 439, 2662588367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr439, pr2662588367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr280787463131724971 : Nat.Prime 280787463131724971 := 
  lucas 2 [2, 5, 12011, 2337752586227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr12011, pr2337752586227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1965512241922074799 : Extra.Classified 1965512241922074799 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 280787463131724971] ⟨pr7, pr280787463131724971, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr3793 : Nat.Prime 3793 := by norm_num
theorem pr15173 : Nat.Prime 15173 := 
  lucas 2 [2, 2, 3793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr487111 : Nat.Prime 487111 := 
  lucas 3 [2, 3, 5, 13, 1249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr1249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19484441 : Nat.Prime 19484441 := 
  lucas 3 [2, 2, 2, 5, 487111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr487111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1966185463784956229 : Extra.Classified 1966185463784956229 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 19, 73, 137, 15173, 19484441] ⟨pr5, pr7, pr19, pr73, pr137, pr15173, pr19484441, trivial⟩ (by decide +kernel)⟩
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr11923 : Nat.Prime 11923 := 
  lucas 5 [2, 3, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr39239 : Nat.Prime 39239 := 
  lucas 7 [2, 23, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78479 : Nat.Prime 78479 := 
  lucas 7 [2, 39239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr65899 : Nat.Prime 65899 := 
  lucas 3 [2, 3, 3, 7, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17660933 : Nat.Prime 17660933 := 
  lucas 2 [2, 2, 67, 65899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr65899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1966525620112205167 : Extra.Classified 1966525620112205167 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 17, 11923, 78479, 17660933] ⟨pr7, pr17, pr11923, pr78479, pr17660933, trivial⟩ (by decide +kernel)⟩
theorem pr4483 : Nat.Prime 4483 := by norm_num
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr65629 : Nat.Prime 65629 := 
  lucas 2 [2, 2, 3, 3, 1823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr87778544672701 : Nat.Prime 87778544672701 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 2621, 65629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, pr5, pr7, pr2621, pr65629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1967556078838592923 : Extra.Classified 1967556078838592923 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 4483, 87778544672701] ⟨pr5, pr4483, pr87778544672701, trivial⟩ (by decide +kernel)⟩
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr10613 : Nat.Prime 10613 := 
  lucas 2 [2, 2, 7, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr295073 : Nat.Prime 295073 := 
  lucas 3 [2, 2, 2, 2, 2, 9221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr9221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84024987481 : Nat.Prime 84024987481 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 7, 113, 295073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr113, pr295073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1968108123043827587 : Extra.Classified 1968108123043827587 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2207, 10613, 84024987481] ⟨pr2207, pr10613, pr84024987481, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr74587 : Nat.Prime 74587 := 
  lucas 2 [2, 3, 31, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr85513 : Nat.Prime 85513 := 
  lucas 5 [2, 2, 2, 3, 7, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8694619789 : Nat.Prime 8694619789 := 
  lucas 2 [2, 2, 3, 37, 229, 85513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr229, pr85513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1147689812149 : Nat.Prime 1147689812149 := 
  lucas 6 [2, 2, 3, 11, 8694619789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr8694619789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1968863020431454417 : Extra.Classified 1968863020431454417 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [23, 74587, 1147689812149] ⟨pr23, pr74587, pr1147689812149, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr16903 : Nat.Prime 16903 := 
  lucas 3 [2, 3, 3, 3, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr36979343 : Nat.Prime 36979343 := 
  lucas 5 [2, 31, 349, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr349, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1969264185993904711 : Extra.Classified 1969264185993904711 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 13, 89, 389, 16903, 36979343] ⟨pr7, pr13, pr89, pr389, pr16903, pr36979343, trivial⟩ (by decide +kernel)⟩
theorem pr3191 : Nat.Prime 3191 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr9437 : Nat.Prime 9437 := by norm_num
theorem pr303302613137 : Nat.Prime 303302613137 := 
  lucas 3 [2, 2, 2, 2, 47, 79, 541, 9437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr47, pr79, pr541, pr9437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1969551629388539849 : Extra.Classified 1969551629388539849 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 11, 37, 3191, 303302613137] ⟨pr5, pr11, pr37, pr3191, pr303302613137, trivial⟩ (by decide +kernel)⟩
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr10663 : Nat.Prime 10663 := 
  lucas 3 [2, 3, 1777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr786371 : Nat.Prime 786371 := 
  lucas 10 [2, 5, 13, 23, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr23, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1846399109 : Nat.Prime 1846399109 := 
  lucas 2 [2, 2, 587, 786371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr587, pr786371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1970095099917152371 : Extra.Classified 1970095099917152371 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 7, 953, 10663, 1846399109] ⟨pr3, pr5, pr7, pr953, pr10663, pr1846399109, trivial⟩ (by decide +kernel)⟩
theorem pr6657631 : Nat.Prime 6657631 := 
  lucas 6 [2, 3, 5, 7, 7, 7, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr7, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr26557 : Nat.Prime 26557 := 
  lucas 2 [2, 2, 3, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr170177257 : Nat.Prime 170177257 := 
  lucas 5 [2, 2, 2, 3, 3, 89, 26557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr89, pr26557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1970247666773112421 : Extra.Classified 1970247666773112421 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [37, 47, 6657631, 170177257] ⟨pr37, pr47, pr6657631, pr170177257, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr6371591 : Nat.Prime 6371591 := 
  lucas 7 [2, 5, 29, 127, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr127, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr25349 : Nat.Prime 25349 := 
  lucas 2 [2, 2, 6337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3398084149 : Nat.Prime 3398084149 := 
  lucas 6 [2, 2, 3, 11171, 25349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11171, pr25349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1970259416672006371 : Extra.Classified 1970259416672006371 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 13, 6371591, 3398084149] ⟨pr7, pr13, pr6371591, pr3398084149, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr5087633 : Nat.Prime 5087633 := 
  lucas 3 [2, 2, 2, 2, 11, 137, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr137, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr523927 : Nat.Prime 523927 := 
  lucas 3 [2, 3, 3, 13, 2239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr2239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18452708941 : Nat.Prime 18452708941 := 
  lucas 11 [2, 2, 3, 5, 587, 523927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr587, pr523927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1971492829900160737 : Extra.Classified 1971492829900160737 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 5087633, 18452708941] ⟨pr3, pr7, pr5087633, pr18452708941, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr12781 : Nat.Prime 12781 := 
  lucas 2 [2, 2, 3, 3, 5, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156028786471 : Nat.Prime 156028786471 := 
  lucas 6 [2, 3, 3, 5, 17, 79, 101, 12781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr79, pr101, pr12781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1971625774339581329 : Extra.Classified 1971625774339581329 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 223, 1619, 156028786471] ⟨pr5, pr7, pr223, pr1619, pr156028786471, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr351077 : Nat.Prime 351077 := 
  lucas 2 [2, 2, 11, 79, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr79, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6319387 : Nat.Prime 6319387 := 
  lucas 2 [2, 3, 3, 351077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr351077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15161 : Nat.Prime 15161 := 
  lucas 3 [2, 2, 2, 5, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727729 : Nat.Prime 727729 := 
  lucas 11 [2, 2, 2, 2, 3, 15161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr15161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8732749 : Nat.Prime 8732749 := 
  lucas 14 [2, 2, 3, 727729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr727729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1972058148741279307 : Extra.Classified 1972058148741279307 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 1021, 6319387, 8732749] ⟨pr5, pr7, pr1021, pr6319387, pr8732749, trivial⟩ (by decide +kernel)⟩
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr6043 : Nat.Prime 6043 := by norm_num
theorem pr205463 : Nat.Prime 205463 := 
  lucas 5 [2, 17, 6043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr6043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr168390432350213 : Nat.Prime 168390432350213 := 
  lucas 3 [2, 2, 31, 43, 281, 547, 205463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr43, pr281, pr547, pr205463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1972357134118044871 : Extra.Classified 1972357134118044871 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [13, 17, 53, 168390432350213] ⟨pr13, pr17, pr53, pr168390432350213, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr35729 : Nat.Prime 35729 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16935547 : Nat.Prime 16935547 := 
  lucas 2 [2, 3, 79, 35729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr35729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67742189 : Nat.Prime 67742189 := 
  lucas 2 [2, 2, 16935547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr16935547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr627592226099759 : Nat.Prime 627592226099759 := 
  lucas 7 [2, 17, 521, 523, 67742189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr521, pr523, pr67742189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1972522366631542541 : Extra.Classified 1972522366631542541 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 449, 627592226099759] ⟨pr7, pr449, pr627592226099759, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1962946998653587031, 1962956879788058599, 1963750940580227521, 1963849063234568591, 1963865684399708371, 1964319084524604791, 1964856307106772587, 1965451546140813371, 1965512241922074799, 1966185463784956229, 1966525620112205167, 1967556078838592923, 1968108123043827587, 1968863020431454417, 1969264185993904711, 1969551629388539849, 1970095099917152371, 1970247666773112421, 1970259416672006371, 1971492829900160737, 1971625774339581329, 1972058148741279307, 1972357134118044871, 1972522366631542541]
theorem checked : Safe Extra.Classified entries :=
  cons item1962946998653587031 (
  cons item1962956879788058599 (
  cons item1963750940580227521 (
  cons item1963849063234568591 (
  cons item1963865684399708371 (
  cons item1964319084524604791 (
  cons item1964856307106772587 (
  cons item1965451546140813371 (
  cons item1965512241922074799 (
  cons item1966185463784956229 (
  cons item1966525620112205167 (
  cons item1967556078838592923 (
  cons item1968108123043827587 (
  cons item1968863020431454417 (
  cons item1969264185993904711 (
  cons item1969551629388539849 (
  cons item1970095099917152371 (
  cons item1970247666773112421 (
  cons item1970259416672006371 (
  cons item1971492829900160737 (
  cons item1971625774339581329 (
  cons item1972058148741279307 (
  cons item1972357134118044871 (
  cons item1972522366631542541 (nil))))))))))))))))))))))))
end Sieve.Check15b119
