import Extra
namespace Sieve.Check15b8
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5449 : Nat.Prime 5449 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr397673 : Nat.Prime 397673 := 
  lucas 3 [2, 2, 2, 11, 4519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr4519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr1927195734487 : Nat.Prime 1927195734487 := 
  lucas 3 [2, 3, 11, 101, 727, 397673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr101, pr727, pr397673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item325539976273825937 : Extra.Classified 325539976273825937 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [31, 5449, 1927195734487] ⟨pr31, pr5449, pr1927195734487, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr29581 : Nat.Prime 29581 := 
  lucas 10 [2, 2, 3, 5, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177487 : Nat.Prime 177487 := 
  lucas 3 [2, 3, 29581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr137959537 : Nat.Prime 137959537 := 
  lucas 15 [2, 2, 2, 2, 3, 11, 13, 101, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr13, pr101, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item326765994864261059 : Extra.Classified 326765994864261059 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 17, 157, 177487, 137959537] ⟨pr5, pr17, pr157, pr177487, pr137959537, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr5791 : Nat.Prime 5791 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr53097929 : Nat.Prime 53097929 := 
  lucas 3 [2, 2, 2, 13, 439, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr439, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9557627221 : Nat.Prime 9557627221 := 
  lucas 2 [2, 2, 3, 3, 5, 53097929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr53097929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item327716806101157939 : Extra.Classified 327716806101157939 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 191, 5791, 9557627221] ⟨pr31, pr191, pr5791, pr9557627221, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29947 : Nat.Prime 29947 := 
  lucas 3 [2, 3, 7, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr17377 : Nat.Prime 17377 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr5521 : Nat.Prime 5521 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr10944270857693 : Nat.Prime 10944270857693 := 
  lucas 2 [2, 2, 19, 19, 79, 5521, 17377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr19, pr79, pr5521, pr17377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item327748079375332303 : Extra.Classified 327748079375332303 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [29947, 10944270857693] ⟨pr29947, pr10944270857693, trivial⟩ (by decide +kernel)⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1801997 : Nat.Prime 1801997 := 
  lucas 2 [2, 2, 7, 139, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr139, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90099851 : Nat.Prime 90099851 := 
  lucas 2 [2, 5, 5, 1801997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1801997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr12900133 : Nat.Prime 12900133 := 
  lucas 6 [2, 2, 3, 3, 7, 7, 71, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr71, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1212612503 : Nat.Prime 1212612503 := 
  lucas 5 [2, 47, 12900133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr12900133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item327768617523111671 : Extra.Classified 327768617523111671 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 90099851, 1212612503] ⟨pr3, pr90099851, pr1212612503, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr22679 : Nat.Prime 22679 := 
  lucas 13 [2, 17, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr25687699374809 : Nat.Prime 25687699374809 := 
  lucas 3 [2, 2, 2, 89, 431, 3691, 22679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr431, pr3691, pr22679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item328879615095679691 : Extra.Classified 328879615095679691 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 31, 59, 25687699374809] ⟨pr7, pr31, pr59, pr25687699374809, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr2791 : Nat.Prime 2791 := by norm_num
theorem pr16747 : Nat.Prime 16747 := 
  lucas 2 [2, 3, 2791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1473737 : Nat.Prime 1473737 := 
  lucas 3 [2, 2, 2, 11, 16747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr16747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr23087 : Nat.Prime 23087 := 
  lucas 5 [2, 7, 17, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42387733 : Nat.Prime 42387733 := 
  lucas 2 [2, 2, 3, 3, 3, 17, 23087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr17, pr23087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item329145843997064641 : Extra.Classified 329145843997064641 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [11, 479, 1473737, 42387733] ⟨pr11, pr479, pr1473737, pr42387733, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr23734979 : Nat.Prime 23734979 := 
  lucas 2 [2, 61, 257, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr257, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr26863 : Nat.Prime 26863 := 
  lucas 5 [2, 3, 11, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295063193 : Nat.Prime 295063193 := 
  lucas 3 [2, 2, 2, 1373, 26863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1373, pr26863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item329155978407813517 : Extra.Classified 329155978407813517 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [47, 23734979, 295063193] ⟨pr47, pr23734979, pr295063193, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr106199047 : Nat.Prime 106199047 := 
  lucas 3 [2, 3, 3, 3, 1103, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1103, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr100312009028603 : Nat.Prime 100312009028603 := 
  lucas 5 [2, 7, 19, 53, 67, 106199047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr53, pr67, pr106199047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item330126821713132537 : Extra.Classified 330126821713132537 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 1097, 100312009028603] ⟨pr3, pr1097, pr100312009028603, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr90196573 : Nat.Prime 90196573 := 
  lucas 2 [2, 2, 3, 19, 19, 47, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr19, pr47, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3066683483 : Nat.Prime 3066683483 := 
  lucas 2 [2, 17, 90196573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr90196573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19725165764068573 : Nat.Prime 19725165764068573 := 
  lucas 2 [2, 2, 3, 3, 29, 61, 101, 3066683483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr61, pr101, pr3066683483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item335327817989167789 : Extra.Classified 335327817989167789 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [17, 19725165764068573] ⟨pr17, pr19725165764068573, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr17669 : Nat.Prime 17669 := 
  lucas 2 [2, 2, 7, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35339 : Nat.Prime 35339 := 
  lucas 2 [2, 17669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6653 : Nat.Prime 6653 := by norm_num
theorem pr26984569 : Nat.Prime 26984569 := 
  lucas 7 [2, 2, 2, 3, 13, 13, 6653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr13, pr6653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr10844426581208453 : Nat.Prime 10844426581208453 := 
  lucas 2 [2, 2, 2843, 35339, 26984569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2843, pr35339, pr26984569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item336177224017464091 : Extra.Classified 336177224017464091 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 10844426581208453] ⟨pr31, pr10844426581208453, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr7809413 : Nat.Prime 7809413 := 
  lucas 2 [2, 2, 13, 179, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr179, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4421 : Nat.Prime 4421 := by norm_num
theorem pr212209 : Nat.Prime 212209 := 
  lucas 11 [2, 2, 2, 2, 3, 4421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr4421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40744129 : Nat.Prime 40744129 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 212209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr212209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item336960806796767407 : Extra.Classified 336960806796767407 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 353, 7809413, 40744129] ⟨pr3, pr353, pr7809413, pr40744129, trivial⟩ (by decide +kernel)⟩
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr5645203 : Nat.Prime 5645203 := 
  lucas 2 [2, 3, 809, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr809, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr59741470721 : Nat.Prime 59741470721 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 17, 89, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr17, pr89, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item337252729738601371 : Extra.Classified 337252729738601371 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5645203, 59741470721] ⟨pr5645203, pr59741470721, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr16007 : Nat.Prime 16007 := 
  lucas 5 [2, 53, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9887 : Nat.Prime 9887 := by norm_num
theorem pr355933 : Nat.Prime 355933 := 
  lucas 5 [2, 2, 3, 3, 9887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr9887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr128941 : Nat.Prime 128941 := 
  lucas 2 [2, 2, 3, 5, 7, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2836703 : Nat.Prime 2836703 := 
  lucas 5 [2, 11, 128941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr128941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item339399628592772217 : Extra.Classified 339399628592772217 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 16007, 355933, 2836703] ⟨pr3, pr7, pr16007, pr355933, pr2836703, trivial⟩ (by decide +kernel)⟩
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr33329 : Nat.Prime 33329 := 
  lucas 3 [2, 2, 2, 2, 2083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr109541 : Nat.Prime 109541 := 
  lucas 2 [2, 2, 5, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10204079345461 : Nat.Prime 10204079345461 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 11, 11, 13, 47, 109541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr11, pr11, pr13, pr47, pr109541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item340091760504869671 : Extra.Classified 340091760504869671 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [33329, 10204079345461] ⟨pr33329, pr10204079345461, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr23909 : Nat.Prime 23909 := 
  lucas 2 [2, 2, 43, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1482359 : Nat.Prime 1482359 := 
  lucas 7 [2, 31, 23909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr23909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2964719 : Nat.Prime 2964719 := 
  lucas 7 [2, 1482359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1482359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5929439 : Nat.Prime 5929439 := 
  lucas 23 [2, 2964719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2964719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47435513 : Nat.Prime 47435513 := 
  lucas 3 [2, 2, 2, 5929439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5929439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6301 : Nat.Prime 6301 := by norm_num
theorem pr680509 : Nat.Prime 680509 := 
  lucas 6 [2, 2, 3, 3, 3, 6301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr6301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645605870322341 : Nat.Prime 645605870322341 := 
  lucas 2 [2, 2, 5, 680509, 47435513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr680509, pr47435513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item340234293659873771 : Extra.Classified 340234293659873771 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 31, 645605870322341] ⟨pr17, pr31, pr645605870322341, trivial⟩ (by decide +kernel)⟩
theorem pr5693 : Nat.Prime 5693 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr76771 : Nat.Prime 76771 := 
  lucas 2 [2, 3, 3, 5, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr702101 : Nat.Prime 702101 := 
  lucas 2 [2, 2, 5, 5, 7, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1617029876131 : Nat.Prime 1617029876131 := 
  lucas 2 [2, 3, 5, 76771, 702101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr76771, pr702101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item340612790138110003 : Extra.Classified 340612790138110003 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [37, 5693, 1617029876131] ⟨pr37, pr5693, pr1617029876131, trivial⟩ (by decide +kernel)⟩
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr109567 : Nat.Prime 109567 := 
  lucas 5 [2, 3, 3, 3, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1095671 : Nat.Prime 1095671 := 
  lucas 11 [2, 5, 109567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr109567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr492463 : Nat.Prime 492463 := 
  lucas 5 [2, 3, 3, 109, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr109, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14838895117 : Nat.Prime 14838895117 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 31, 492463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr31, pr492463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item341429488086509671 : Extra.Classified 341429488086509671 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 1095671, 14838895117] ⟨pr3, pr7, pr1095671, pr14838895117, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr65309 : Nat.Prime 65309 := 
  lucas 2 [2, 2, 29, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18939611 : Nat.Prime 18939611 := 
  lucas 2 [2, 5, 29, 65309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr65309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13591 : Nat.Prime 13591 := 
  lucas 3 [2, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81547 : Nat.Prime 81547 := 
  lucas 3 [2, 3, 13591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr489283 : Nat.Prime 489283 := 
  lucas 2 [2, 3, 81547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr81547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4512167827 : Nat.Prime 4512167827 := 
  lucas 2 [2, 3, 29, 53, 489283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr53, pr489283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18048671309 : Nat.Prime 18048671309 := 
  lucas 2 [2, 2, 4512167827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4512167827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item341834813659321823 : Extra.Classified 341834813659321823 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [18939611, 18048671309] ⟨pr18939611, pr18048671309, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr39749 : Nat.Prime 39749 := 
  lucas 2 [2, 2, 19, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31123 : Nat.Prime 31123 := 
  lucas 3 [2, 3, 3, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2614333 : Nat.Prime 2614333 := 
  lucas 5 [2, 2, 3, 7, 31123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3292697 : Nat.Prime 3292697 := 
  lucas 5 [2, 2, 2, 11, 17, 31, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr17, pr31, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item342167597231089673 : Extra.Classified 342167597231089673 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [39749, 2614333, 3292697] ⟨pr39749, pr2614333, pr3292697, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr19477 : Nat.Prime 19477 := 
  lucas 6 [2, 2, 3, 3, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2687827 : Nat.Prime 2687827 := 
  lucas 2 [2, 3, 23, 19477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr19477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6871 : Nat.Prime 6871 := by norm_num
theorem pr906973 : Nat.Prime 906973 := 
  lucas 5 [2, 2, 3, 11, 6871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr6871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19953407 : Nat.Prime 19953407 := 
  lucas 5 [2, 11, 906973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr906973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item343508515420553057 : Extra.Classified 343508515420553057 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 61, 2687827, 19953407] ⟨pr3, pr5, pr7, pr61, pr2687827, pr19953407, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr23719 : Nat.Prime 23719 := 
  lucas 6 [2, 3, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr15991 : Nat.Prime 15991 := 
  lucas 12 [2, 3, 5, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6994875935819 : Nat.Prime 6994875935819 := 
  lucas 2 [2, 9221, 15991, 23719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9221, pr15991, pr23719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item343735198362089671 : Extra.Classified 343735198362089671 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [157, 313, 6994875935819] ⟨pr157, pr313, pr6994875935819, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr74197 : Nat.Prime 74197 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr154079 : Nat.Prime 154079 := 
  lucas 7 [2, 41, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22864399127 : Nat.Prime 22864399127 := 
  lucas 5 [2, 74197, 154079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr74197, pr154079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr320101587779 : Nat.Prime 320101587779 := 
  lucas 2 [2, 7, 22864399127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr22864399127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr344029821668655809 : Nat.Prime 344029821668655809 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 2399, 320101587779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr2399, pr320101587779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item344029821668655817 : Extra.Classified 344029821668655817 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [344029821668655809] ⟨pr344029821668655809, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr3823 : Nat.Prime 3823 := by norm_num
theorem pr7541 : Nat.Prime 7541 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr1154957133067 : Nat.Prime 1154957133067 := 
  lucas 2 [2, 3, 11, 607, 3823, 7541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr607, pr3823, pr7541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr662945394380459 : Nat.Prime 662945394380459 := 
  lucas 2 [2, 7, 41, 1154957133067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr1154957133067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item344068659683462317 : Extra.Classified 344068659683462317 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 173, 662945394380459] ⟨pr3, pr173, pr662945394380459, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [325539976273825937, 326765994864261059, 327716806101157939, 327748079375332303, 327768617523111671, 328879615095679691, 329145843997064641, 329155978407813517, 330126821713132537, 335327817989167789, 336177224017464091, 336960806796767407, 337252729738601371, 339399628592772217, 340091760504869671, 340234293659873771, 340612790138110003, 341429488086509671, 341834813659321823, 342167597231089673, 343508515420553057, 343735198362089671, 344029821668655817, 344068659683462317]
theorem checked : Safe Extra.Classified entries :=
  cons item325539976273825937 (
  cons item326765994864261059 (
  cons item327716806101157939 (
  cons item327748079375332303 (
  cons item327768617523111671 (
  cons item328879615095679691 (
  cons item329145843997064641 (
  cons item329155978407813517 (
  cons item330126821713132537 (
  cons item335327817989167789 (
  cons item336177224017464091 (
  cons item336960806796767407 (
  cons item337252729738601371 (
  cons item339399628592772217 (
  cons item340091760504869671 (
  cons item340234293659873771 (
  cons item340612790138110003 (
  cons item341429488086509671 (
  cons item341834813659321823 (
  cons item342167597231089673 (
  cons item343508515420553057 (
  cons item343735198362089671 (
  cons item344029821668655817 (
  cons item344068659683462317 (nil))))))))))))))))))))))))
end Sieve.Check15b8
