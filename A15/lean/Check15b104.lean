import Extra
namespace Sieve.Check15b104
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2999 : Nat.Prime 2999 := by norm_num
theorem pr23993 : Nat.Prime 23993 := 
  lucas 3 [2, 2, 2, 2999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr6382139 : Nat.Prime 6382139 := 
  lucas 6 [2, 7, 19, 23993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr23993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr242521283 : Nat.Prime 242521283 := 
  lucas 2 [2, 19, 6382139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr6382139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr16651 : Nat.Prime 16651 := 
  lucas 2 [2, 3, 3, 5, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr7182442153 : Nat.Prime 7182442153 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 1997, 16651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr1997, pr16651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1741895086018842427 : Extra.Classified 1741895086018842427 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [242521283, 7182442153] ⟨pr242521283, pr7182442153, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr72901 : Nat.Prime 72901 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3353447 : Nat.Prime 3353447 := 
  lucas 5 [2, 23, 72901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr72901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23977 : Nat.Prime 23977 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr7576733 : Nat.Prime 7576733 := 
  lucas 2 [2, 2, 79, 23977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr23977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1742060534453158529 : Extra.Classified 1742060534453158529 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 23, 271, 3353447, 7576733] ⟨pr11, pr23, pr271, pr3353447, pr7576733, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr33427 : Nat.Prime 33427 := 
  lucas 2 [2, 3, 3, 3, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr6131 : Nat.Prime 6131 := by norm_num
theorem pr12263 : Nat.Prime 12263 := 
  lucas 5 [2, 6131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24527 : Nat.Prime 24527 := 
  lucas 5 [2, 12263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3580943 : Nat.Prime 3580943 := 
  lucas 5 [2, 73, 24527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr24527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7421411262983 : Nat.Prime 7421411262983 := 
  lucas 5 [2, 31, 33427, 3580943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr33427, pr3580943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14842822525967 : Nat.Prime 14842822525967 := 
  lucas 5 [2, 7421411262983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7421411262983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1742502836080956091 : Extra.Classified 1742502836080956091 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 31, 541, 14842822525967] ⟨pr7, pr31, pr541, pr14842822525967, trivial⟩ (by decide +kernel)⟩
theorem pr5557 : Nat.Prime 5557 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr18553 : Nat.Prime 18553 := 
  lucas 5 [2, 2, 2, 3, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr185531 : Nat.Prime 185531 := 
  lucas 2 [2, 5, 18553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr18553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10115780554339 : Nat.Prime 10115780554339 := 
  lucas 3 [2, 3, 43, 233, 907, 185531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr233, pr907, pr185531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1742615168754317537 : Extra.Classified 1742615168754317537 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 5557, 10115780554339] ⟨pr31, pr5557, pr10115780554339, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr65260553 : Nat.Prime 65260553 := 
  lucas 5 [2, 2, 2, 7, 7, 7, 17, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr7, pr17, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr137177682407 : Nat.Prime 137177682407 := 
  lucas 5 [2, 1051, 65260553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1051, pr65260553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2743553648141 : Nat.Prime 2743553648141 := 
  lucas 2 [2, 2, 5, 137177682407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr137177682407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr252406935628973 : Nat.Prime 252406935628973 := 
  lucas 2 [2, 2, 23, 2743553648141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr2743553648141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1742869890518058821 : Extra.Classified 1742869890518058821 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 1381, 252406935628973] ⟨pr5, pr1381, pr252406935628973, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr502807 : Nat.Prime 502807 := 
  lucas 3 [2, 3, 47, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1254000659 : Nat.Prime 1254000659 := 
  lucas 2 [2, 29, 43, 502807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr43, pr502807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr28559 : Nat.Prime 28559 := 
  lucas 11 [2, 109, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57119 : Nat.Prime 57119 := 
  lucas 19 [2, 28559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr28559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr581326871713772837 : Nat.Prime 581326871713772837 := 
  lucas 2 [2, 2, 2029, 57119, 1254000659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2029, pr57119, pr1254000659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1743980615141318527 : Extra.Classified 1743980615141318527 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 581326871713772837] ⟨pr3, pr581326871713772837, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr12241 : Nat.Prime 12241 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13220281 : Nat.Prime 13220281 := 
  lucas 17 [2, 2, 2, 3, 3, 3, 5, 12241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr12241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1744189714838758331 : Extra.Classified 1744189714838758331 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 23, 31, 89, 229, 1297, 13220281] ⟨pr7, pr23, pr31, pr89, pr229, pr1297, pr13220281, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1461151 : Nat.Prime 1461151 := 
  lucas 3 [2, 3, 3, 5, 5, 17, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr17, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8017 : Nat.Prime 8017 := by norm_num
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr143472233 : Nat.Prime 143472233 := 
  lucas 3 [2, 2, 2, 2237, 8017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2237, pr8017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397991974343 : Nat.Prime 397991974343 := 
  lucas 5 [2, 19, 73, 143472233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr73, pr143472233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1744579113909747403 : Extra.Classified 1744579113909747403 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 1461151, 397991974343] ⟨pr3, pr1461151, pr397991974343, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr302779 : Nat.Prime 302779 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3633349 : Nat.Prime 3633349 := 
  lucas 2 [2, 2, 3, 302779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr302779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr582623 : Nat.Prime 582623 := 
  lucas 5 [2, 523, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr523, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105843634721351 : Nat.Prime 105843634721351 := 
  lucas 7 [2, 5, 5, 582623, 3633349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr582623, pr3633349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1744832318381471299 : Extra.Classified 1744832318381471299 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 157, 105843634721351] ⟨pr3, pr5, pr7, pr157, pr105843634721351, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr9239 : Nat.Prime 9239 := by norm_num
theorem pr2977766657 : Nat.Prime 2977766657 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 1259, 9239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr1259, pr9239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1745517833049663103 : Extra.Classified 1745517833049663103 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 53, 1093, 3373, 2977766657] ⟨pr3, pr53, pr1093, pr3373, pr2977766657, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr16883 : Nat.Prime 16883 := 
  lucas 2 [2, 23, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127128415979 : Nat.Prime 127128415979 := 
  lucas 2 [2, 19, 29, 6833, 16883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr29, pr6833, pr16883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1810817157204877 : Nat.Prime 1810817157204877 := 
  lucas 19 [2, 2, 3, 1187, 127128415979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1187, pr127128415979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1747438556702708353 : Extra.Classified 1747438556702708353 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 193, 1810817157204877] ⟨pr5, pr193, pr1810817157204877, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr4332001 : Nat.Prime 4332001 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 5, 5, 5, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26685602680111 : Nat.Prime 26685602680111 := 
  lucas 3 [2, 3, 5, 11, 11, 1697, 4332001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr11, pr1697, pr4332001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1747560062712433153 : Extra.Classified 1747560062712433153 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 83, 263, 26685602680111] ⟨pr3, pr83, pr263, pr26685602680111, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr65827 : Nat.Prime 65827 := 
  lucas 2 [2, 3, 3, 3, 23, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr210731 : Nat.Prime 210731 := 
  lucas 2 [2, 5, 13, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1381973899 : Nat.Prime 1381973899 := 
  lucas 2 [2, 3, 1093, 210731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1093, pr210731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr363884783397893 : Nat.Prime 363884783397893 := 
  lucas 2 [2, 2, 65827, 1381973899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr65827, pr1381973899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1747738614660080087 : Extra.Classified 1747738614660080087 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 1601, 363884783397893] ⟨pr3, pr1601, pr363884783397893, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr20359 : Nat.Prime 20359 := 
  lucas 11 [2, 3, 3, 3, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9365141 : Nat.Prime 9365141 := 
  lucas 3 [2, 2, 5, 23, 20359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr20359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74921129 : Nat.Prime 74921129 := 
  lucas 3 [2, 2, 2, 9365141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9365141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr724046031980191 : Nat.Prime 724046031980191 := 
  lucas 6 [2, 3, 3, 3, 3, 3, 5, 41, 97, 74921129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr41, pr97, pr74921129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1748571167232161273 : Extra.Classified 1748571167232161273 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 7, 23, 724046031980191] ⟨pr3, pr5, pr7, pr23, pr724046031980191, trivial⟩ (by decide +kernel)⟩
theorem pr26833 : Nat.Prime 26833 := 
  lucas 5 [2, 2, 2, 2, 3, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr429329 : Nat.Prime 429329 := 
  lucas 3 [2, 2, 2, 2, 26833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr26833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr1785029 : Nat.Prime 1785029 := 
  lucas 3 [2, 2, 7, 37, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20021 : Nat.Prime 20021 := 
  lucas 3 [2, 2, 5, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4074139479427 : Nat.Prime 4074139479427 := 
  lucas 2 [2, 3, 19, 20021, 1785029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr20021, pr1785029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1749146228562914491 : Extra.Classified 1749146228562914491 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [429329, 4074139479427] ⟨pr429329, pr4074139479427, trivial⟩ (by decide +kernel)⟩
theorem pr244721 : Nat.Prime 244721 := 
  lucas 17 [2, 2, 2, 2, 5, 7, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22817 : Nat.Prime 22817 := 
  lucas 3 [2, 2, 2, 2, 2, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr58365887 : Nat.Prime 58365887 := 
  lucas 5 [2, 1279, 22817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1279, pr22817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1050585967 : Nat.Prime 1050585967 := 
  lucas 3 [2, 3, 3, 58365887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr58365887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18910547407 : Nat.Prime 18910547407 := 
  lucas 6 [2, 3, 3, 1050585967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1050585967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr340389853327 : Nat.Prime 340389853327 := 
  lucas 5 [2, 3, 3, 18910547407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr18910547407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1749311451216772123 : Extra.Classified 1749311451216772123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 244721, 340389853327] ⟨pr3, pr7, pr244721, pr340389853327, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr98713 : Nat.Prime 98713 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7502189 : Nat.Prime 7502189 := 
  lucas 2 [2, 2, 19, 98713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr98713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr164368207 : Nat.Prime 164368207 := 
  lucas 3 [2, 3, 3, 17, 521, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr521, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1749799202042777729 : Extra.Classified 1749799202042777729 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [3, 11, 43, 7502189, 164368207] ⟨pr3, pr11, pr43, pr7502189, pr164368207, trivial⟩ (by decide +kernel)⟩
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr67169 : Nat.Prime 67169 := 
  lucas 3 [2, 2, 2, 2, 2, 2099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr52801367 : Nat.Prime 52801367 := 
  lucas 5 [2, 2447, 10789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2447, pr10789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50021458242404393 : Nat.Prime 50021458242404393 := 
  lucas 3 [2, 2, 2, 41, 43, 67169, 52801367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr43, pr67169, pr52801367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1750751038484153759 : Extra.Classified 1750751038484153759 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 50021458242404393] ⟨pr5, pr7, pr50021458242404393, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr7541 : Nat.Prime 7541 := by norm_num
theorem pr59332589 : Nat.Prime 59332589 := 
  lucas 2 [2, 2, 7, 281, 7541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr281, pr7541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5351 : Nat.Prime 5351 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr1405279621 : Nat.Prime 1405279621 := 
  lucas 6 [2, 2, 3, 3, 5, 1459, 5351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr1459, pr5351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1750956441840244181 : Extra.Classified 1750956441840244181 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 59332589, 1405279621] ⟨pr3, pr7, pr59332589, pr1405279621, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr93727009 : Nat.Prime 93727009 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 503, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr503, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr637370279670557 : Nat.Prime 637370279670557 := 
  lucas 2 [2, 2, 31, 173, 317, 93727009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr173, pr317, pr93727009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1751493528534690637 : Nat.Prime 1751493528534690637 := 
  lucas 5 [2, 2, 3, 229, 637370279670557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr229, pr637370279670557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1751493528534690641 : Extra.Classified 1751493528534690641 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1751493528534690637] ⟨pr1751493528534690637, trivial⟩ (by decide +kernel)⟩
theorem pr9173 : Nat.Prime 9173 := by norm_num
theorem pr9686689 : Nat.Prime 9686689 := 
  lucas 14 [2, 2, 2, 2, 2, 3, 11, 9173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr9173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr323483383 : Nat.Prime 323483383 := 
  lucas 3 [2, 3, 3, 3, 3, 1009, 1979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr1009, pr1979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1751616956633987837 : Extra.Classified 1751616956633987837 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 43, 9686689, 323483383] ⟨pr13, pr43, pr9686689, pr323483383, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24659 : Nat.Prime 24659 := 
  lucas 2 [2, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr40927 : Nat.Prime 40927 := 
  lucas 3 [2, 3, 19, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227554121 : Nat.Prime 227554121 := 
  lucas 6 [2, 2, 2, 5, 139, 40927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr139, pr40927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr318575769401 : Nat.Prime 318575769401 := 
  lucas 6 [2, 2, 2, 5, 5, 7, 227554121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr7, pr227554121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1751834457178015781 : Extra.Classified 1751834457178015781 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [223, 24659, 318575769401] ⟨pr223, pr24659, pr318575769401, trivial⟩ (by decide +kernel)⟩
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1973779 : Nat.Prime 1973779 := 
  lucas 10 [2, 3, 313, 1051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr313, pr1051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr17117 : Nat.Prime 17117 := 
  lucas 3 [2, 2, 11, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26942159 : Nat.Prime 26942159 := 
  lucas 19 [2, 787, 17117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr787, pr17117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1751944849691742029 : Extra.Classified 1751944849691742029 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 11, 599, 1973779, 26942159] ⟨pr5, pr11, pr599, pr1973779, pr26942159, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr82699003 : Nat.Prime 82699003 := 
  lucas 2 [2, 3, 3, 3, 59, 101, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr59, pr101, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76910072791 : Nat.Prime 76910072791 := 
  lucas 6 [2, 3, 5, 31, 82699003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr82699003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7698083005796773 : Nat.Prime 7698083005796773 := 
  lucas 5 [2, 2, 3, 19, 439, 76910072791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr439, pr76910072791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92376996069561277 : Nat.Prime 92376996069561277 := 
  lucas 2 [2, 2, 3, 7698083005796773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7698083005796773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1755162925321665287 : Extra.Classified 1755162925321665287 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [19, 92376996069561277] ⟨pr19, pr92376996069561277, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1741895086018842427, 1742060534453158529, 1742502836080956091, 1742615168754317537, 1742869890518058821, 1743980615141318527, 1744189714838758331, 1744579113909747403, 1744832318381471299, 1745517833049663103, 1747438556702708353, 1747560062712433153, 1747738614660080087, 1748571167232161273, 1749146228562914491, 1749311451216772123, 1749799202042777729, 1750751038484153759, 1750956441840244181, 1751493528534690641, 1751616956633987837, 1751834457178015781, 1751944849691742029, 1755162925321665287]
theorem checked : Safe Extra.Classified entries :=
  cons item1741895086018842427 (
  cons item1742060534453158529 (
  cons item1742502836080956091 (
  cons item1742615168754317537 (
  cons item1742869890518058821 (
  cons item1743980615141318527 (
  cons item1744189714838758331 (
  cons item1744579113909747403 (
  cons item1744832318381471299 (
  cons item1745517833049663103 (
  cons item1747438556702708353 (
  cons item1747560062712433153 (
  cons item1747738614660080087 (
  cons item1748571167232161273 (
  cons item1749146228562914491 (
  cons item1749311451216772123 (
  cons item1749799202042777729 (
  cons item1750751038484153759 (
  cons item1750956441840244181 (
  cons item1751493528534690641 (
  cons item1751616956633987837 (
  cons item1751834457178015781 (
  cons item1751944849691742029 (
  cons item1755162925321665287 (nil))))))))))))))))))))))))
end Sieve.Check15b104
