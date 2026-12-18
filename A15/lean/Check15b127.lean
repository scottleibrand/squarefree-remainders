import Extra
namespace Sieve.Check15b127
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5101 : Nat.Prime 5101 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr111791 : Nat.Prime 111791 := 
  lucas 7 [2, 5, 7, 1597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr32029 : Nat.Prime 32029 := 
  lucas 2 [2, 2, 3, 17, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4712216655852463 : Nat.Prime 4712216655852463 := 
  lucas 3 [2, 3, 43, 5101, 32029, 111791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr5101, pr32029, pr111791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2087511978542641141 : Extra.Classified 2087511978542641141 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [443, 4712216655852463] ⟨pr443, pr4712216655852463, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr4591 : Nat.Prime 4591 := by norm_num
theorem pr4591001 : Nat.Prime 4591001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 4591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr4591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9182003 : Nat.Prime 9182003 := 
  lucas 2 [2, 4591001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4591001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr33223 : Nat.Prime 33223 := 
  lucas 10 [2, 3, 7, 7, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr735756559 : Nat.Prime 735756559 := 
  lucas 3 [2, 3, 3691, 33223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3691, pr33223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2087517149990373217 : Extra.Classified 2087517149990373217 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 103, 9182003, 735756559] ⟨pr3, pr103, pr9182003, pr735756559, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr51803 : Nat.Prime 51803 := 
  lucas 2 [2, 59, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr205621175827 : Nat.Prime 205621175827 := 
  lucas 2 [2, 3, 3, 11, 79, 101, 157, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr79, pr101, pr157, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5757392923157 : Nat.Prime 5757392923157 := 
  lucas 2 [2, 2, 7, 205621175827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr205621175827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2087751579188115521 : Extra.Classified 2087751579188115521 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 51803, 5757392923157] ⟨pr7, pr51803, pr5757392923157, trivial⟩ (by decide +kernel)⟩
theorem pr7457 : Nat.Prime 7457 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr20161 : Nat.Prime 20161 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr954461 : Nat.Prime 954461 := 
  lucas 2 [2, 2, 5, 13, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr279984023615551 : Nat.Prime 279984023615551 := 
  lucas 3 [2, 3, 5, 5, 97, 20161, 954461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr97, pr20161, pr954461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2087840864101171999 : Extra.Classified 2087840864101171999 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7457, 279984023615551] ⟨pr7457, pr279984023615551, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr16811 : Nat.Prime 16811 := 
  lucas 7 [2, 5, 41, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33623 : Nat.Prime 33623 := 
  lucas 5 [2, 16811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr99405390811 : Nat.Prime 99405390811 := 
  lucas 3 [2, 3, 5, 11, 17, 17, 31, 33623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr17, pr17, pr31, pr33623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2089133614306618303 : Extra.Classified 2089133614306618303 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [17, 149, 8297, 99405390811] ⟨pr17, pr149, pr8297, pr99405390811, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr9463 : Nat.Prime 9463 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr26423 : Nat.Prime 26423 := 
  lucas 5 [2, 11, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr12671 : Nat.Prime 12671 := 
  lucas 14 [2, 5, 7, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25343 : Nat.Prime 25343 := 
  lucas 5 [2, 12671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr658919 : Nat.Prime 658919 := 
  lucas 7 [2, 13, 25343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr25343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1317839 : Nat.Prime 1317839 := 
  lucas 23 [2, 658919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr658919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2089445626032077083 : Extra.Classified 2089445626032077083 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 373, 9463, 26423, 1317839] ⟨pr17, pr373, pr9463, pr26423, pr1317839, trivial⟩ (by decide +kernel)⟩
theorem pr8243 : Nat.Prime 8243 := by norm_num
theorem pr3429089 : Nat.Prime 3429089 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 8243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr8243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109730849 : Nat.Prime 109730849 := 
  lucas 3 [2, 2, 2, 2, 2, 3429089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3429089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr110477 : Nat.Prime 110477 := 
  lucas 2 [2, 2, 71, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1988587 : Nat.Prime 1988587 := 
  lucas 2 [2, 3, 3, 110477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr110477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151132613 : Nat.Prime 151132613 := 
  lucas 2 [2, 2, 19, 1988587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1988587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr906795679 : Nat.Prime 906795679 := 
  lucas 3 [2, 3, 151132613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr151132613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2089572654250232939 : Extra.Classified 2089572654250232939 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 109730849, 906795679] ⟨pr3, pr7, pr109730849, pr906795679, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr36947 : Nat.Prime 36947 := 
  lucas 2 [2, 7, 7, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1047225769 : Nat.Prime 1047225769 := 
  lucas 11 [2, 2, 2, 3, 1181, 36947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1181, pr36947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr349773406847 : Nat.Prime 349773406847 := 
  lucas 5 [2, 167, 1047225769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr1047225769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr696593327046583933 : Nat.Prime 696593327046583933 := 
  lucas 2 [2, 2, 3, 3, 7, 7, 1129, 349773406847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr1129, pr349773406847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2089779981139751807 : Extra.Classified 2089779981139751807 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 696593327046583933] ⟨pr3, pr696593327046583933, trivial⟩ (by decide +kernel)⟩
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr23929 : Nat.Prime 23929 := 
  lucas 7 [2, 2, 2, 3, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr430723 : Nat.Prime 430723 := 
  lucas 2 [2, 3, 3, 23929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr9103 : Nat.Prime 9103 := by norm_num
theorem pr8937616697 : Nat.Prime 8937616697 := 
  lucas 3 [2, 2, 2, 31, 37, 107, 9103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr37, pr107, pr9103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2090352932583989557 : Extra.Classified 2090352932583989557 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 181, 430723, 8937616697] ⟨pr3, pr181, pr430723, pr8937616697, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr9497 : Nat.Prime 9497 := by norm_num
theorem pr5546249 : Nat.Prime 5546249 := 
  lucas 3 [2, 2, 2, 73, 9497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr73, pr9497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr144731 : Nat.Prime 144731 := 
  lucas 2 [2, 5, 41, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9043 : Nat.Prime 9043 := by norm_num
theorem pr2617604867 : Nat.Prime 2617604867 := 
  lucas 2 [2, 9043, 144731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9043, pr144731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376935100849 : Nat.Prime 376935100849 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 2617604867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr2617604867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2090575926148665433 : Extra.Classified 2090575926148665433 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5546249, 376935100849] ⟨pr5546249, pr376935100849, trivial⟩ (by decide +kernel)⟩
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr18269 : Nat.Prime 18269 := 
  lucas 2 [2, 2, 4567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2922837579481 : Nat.Prime 2922837579481 := 
  lucas 22 [2, 2, 2, 3, 5, 7, 7, 7, 13, 13, 23, 18269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr7, pr7, pr13, pr13, pr23, pr18269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2091883624147290271 : Extra.Classified 2091883624147290271 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [751, 953, 2922837579481] ⟨pr751, pr953, pr2922837579481, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr61745353 : Nat.Prime 61745353 := 
  lucas 5 [2, 2, 2, 3, 89, 137, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr89, pr137, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1613676331 : Nat.Prime 1613676331 := 
  lucas 2 [2, 3, 3, 3, 3, 5, 7, 7, 109, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr7, pr109, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2092377308392136767 : Extra.Classified 2092377308392136767 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 61745353, 1613676331] ⟨pr3, pr7, pr61745353, pr1613676331, trivial⟩ (by decide +kernel)⟩
theorem pr77377 : Nat.Prime 77377 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr65407 : Nat.Prime 65407 := 
  lucas 3 [2, 3, 11, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2223839 : Nat.Prime 2223839 := 
  lucas 7 [2, 17, 65407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr65407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17119112623 : Nat.Prime 17119112623 := 
  lucas 5 [2, 3, 1283, 2223839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1283, pr2223839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2094233037916626083 : Extra.Classified 2094233037916626083 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 17, 31, 77377, 17119112623] ⟨pr3, pr17, pr31, pr77377, pr17119112623, trivial⟩ (by decide +kernel)⟩
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr6367 : Nat.Prime 6367 := by norm_num
theorem pr560297 : Nat.Prime 560297 := 
  lucas 3 [2, 2, 2, 11, 6367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr6367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr13539016709 : Nat.Prime 13539016709 := 
  lucas 2 [2, 2, 7, 863, 560297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr863, pr560297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr946539736159609 : Nat.Prime 946539736159609 := 
  lucas 13 [2, 2, 2, 3, 3, 971, 13539016709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr971, pr13539016709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2094692436121216765 : Extra.Classified 2094692436121216765 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2213, 946539736159609] ⟨pr2213, pr946539736159609, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr571601 : Nat.Prime 571601 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 1429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr1429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr2713177 : Nat.Prime 2713177 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 53, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr53, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27131771 : Nat.Prime 27131771 := 
  lucas 6 [2, 5, 2713177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2713177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54263543 : Nat.Prime 54263543 := 
  lucas 5 [2, 27131771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27131771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr186102572654059 : Nat.Prime 186102572654059 := 
  lucas 2 [2, 3, 571601, 54263543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr571601, pr54263543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4466461743697417 : Nat.Prime 4466461743697417 := 
  lucas 5 [2, 2, 2, 3, 186102572654059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr186102572654059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2094770557794088829 : Extra.Classified 2094770557794088829 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 67, 4466461743697417] ⟨pr7, pr67, pr4466461743697417, trivial⟩ (by decide +kernel)⟩
theorem pr18191 : Nat.Prime 18191 := 
  lucas 29 [2, 5, 17, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249419 : Nat.Prime 249419 := 
  lucas 2 [2, 13, 53, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr53, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr6416981 : Nat.Prime 6416981 := 
  lucas 2 [2, 2, 5, 71, 4519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr71, pr4519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr462022633 : Nat.Prime 462022633 := 
  lucas 10 [2, 2, 2, 3, 3, 6416981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr6416981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2096280325416229373 : Extra.Classified 2096280325416229373 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [18191, 249419, 462022633] ⟨pr18191, pr249419, pr462022633, trivial⟩ (by decide +kernel)⟩
theorem pr23297 : Nat.Prime 23297 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr7036896721 : Nat.Prime 7036896721 := 
  lucas 31 [2, 2, 2, 2, 3, 5, 7, 613, 6833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr613, pr6833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1139977268803 : Nat.Prime 1139977268803 := 
  lucas 2 [2, 3, 3, 3, 3, 7036896721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7036896721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2098085984072975821 : Extra.Classified 2098085984072975821 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [79, 23297, 1139977268803] ⟨pr79, pr23297, pr1139977268803, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11024791 : Nat.Prime 11024791 := 
  lucas 3 [2, 3, 5, 7, 47, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr47, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr1313824343471 : Nat.Prime 1313824343471 := 
  lucas 19 [2, 5, 17, 701, 11024791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr701, pr11024791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2098877744898258067 : Extra.Classified 2098877744898258067 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 127, 599, 1313824343471] ⟨pr3, pr7, pr127, pr599, pr1313824343471, trivial⟩ (by decide +kernel)⟩
theorem pr9281 : Nat.Prime 9281 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr115079 : Nat.Prime 115079 := 
  lucas 17 [2, 163, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6329 : Nat.Prime 6329 := by norm_num
theorem pr2099123072855598457 : Nat.Prime 2099123072855598457 := 
  lucas 5 [2, 2, 2, 3, 3, 19, 227, 6329, 9281, 115079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr19, pr227, pr6329, pr9281, pr115079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2099123072855598521 : Extra.Classified 2099123072855598521 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [2099123072855598457] ⟨pr2099123072855598457, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr30931 : Nat.Prime 30931 := 
  lucas 2 [2, 3, 5, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2536343 : Nat.Prime 2536343 := 
  lucas 5 [2, 41, 30931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr30931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5072687 : Nat.Prime 5072687 := 
  lucas 5 [2, 2536343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2536343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr542310821797 : Nat.Prime 542310821797 := 
  lucas 2 [2, 2, 3, 59, 151, 5072687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr151, pr5072687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2100271654561037791 : Extra.Classified 2100271654561037791 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [41, 59, 1601, 542310821797] ⟨pr41, pr59, pr1601, pr542310821797, trivial⟩ (by decide +kernel)⟩
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr27430499 : Nat.Prime 27430499 := 
  lucas 2 [2, 2389, 5741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2389, pr5741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14939 : Nat.Prime 14939 := 
  lucas 2 [2, 7, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29879 : Nat.Prime 29879 := 
  lucas 11 [2, 14939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29505451666357 : Nat.Prime 29505451666357 := 
  lucas 2 [2, 2, 3, 3, 29879, 27430499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29879, pr27430499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2100434093224622117 : Nat.Prime 2100434093224622117 := 
  lucas 2 [2, 2, 13, 37, 37, 29505451666357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr37, pr29505451666357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2100434093224622149 : Extra.Classified 2100434093224622149 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2100434093224622117] ⟨pr2100434093224622117, trivial⟩ (by decide +kernel)⟩
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr993679 : Nat.Prime 993679 := 
  lucas 7 [2, 3, 7, 59, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr59, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr32573 : Nat.Prime 32573 := 
  lucas 2 [2, 2, 17, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr420160575832121567 : Nat.Prime 420160575832121567 := 
  lucas 5 [2, 13, 17, 43, 683, 32573, 993679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr43, pr683, pr32573, pr993679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2100802879160607899 : Extra.Classified 2100802879160607899 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 420160575832121567] ⟨pr5, pr420160575832121567, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr21317 : Nat.Prime 21317 := 
  lucas 2 [2, 2, 73, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr441200503 : Nat.Prime 441200503 := 
  lucas 3 [2, 3, 3, 2251, 10889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2251, pr10889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2101534927098308599 : Extra.Classified 2101534927098308599 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 137, 233, 21317, 441200503] ⟨pr7, pr137, pr233, pr21317, pr441200503, trivial⟩ (by decide +kernel)⟩
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr3767 : Nat.Prime 3767 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr19429 : Nat.Prime 19429 := 
  lucas 6 [2, 2, 3, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr544013 : Nat.Prime 544013 := 
  lucas 2 [2, 2, 7, 19429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19584469 : Nat.Prime 19584469 := 
  lucas 2 [2, 2, 3, 3, 544013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr544013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27457425539 : Nat.Prime 27457425539 := 
  lucas 2 [2, 701, 19584469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr701, pr19584469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2101637287027986779 : Extra.Classified 2101637287027986779 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 13, 521, 3767, 27457425539] ⟨pr3, pr13, pr521, pr3767, pr27457425539, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2087511978542641141, 2087517149990373217, 2087751579188115521, 2087840864101171999, 2089133614306618303, 2089445626032077083, 2089572654250232939, 2089779981139751807, 2090352932583989557, 2090575926148665433, 2091883624147290271, 2092377308392136767, 2094233037916626083, 2094692436121216765, 2094770557794088829, 2096280325416229373, 2098085984072975821, 2098877744898258067, 2099123072855598521, 2100271654561037791, 2100434093224622149, 2100802879160607899, 2101534927098308599, 2101637287027986779]
theorem checked : Safe Extra.Classified entries :=
  cons item2087511978542641141 (
  cons item2087517149990373217 (
  cons item2087751579188115521 (
  cons item2087840864101171999 (
  cons item2089133614306618303 (
  cons item2089445626032077083 (
  cons item2089572654250232939 (
  cons item2089779981139751807 (
  cons item2090352932583989557 (
  cons item2090575926148665433 (
  cons item2091883624147290271 (
  cons item2092377308392136767 (
  cons item2094233037916626083 (
  cons item2094692436121216765 (
  cons item2094770557794088829 (
  cons item2096280325416229373 (
  cons item2098085984072975821 (
  cons item2098877744898258067 (
  cons item2099123072855598521 (
  cons item2100271654561037791 (
  cons item2100434093224622149 (
  cons item2100802879160607899 (
  cons item2101534927098308599 (
  cons item2101637287027986779 (nil))))))))))))))))))))))))
end Sieve.Check15b127
