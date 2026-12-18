import Extra
namespace Sieve.Check15b98
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13217 : Nat.Prime 13217 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3014665300896523 : Nat.Prime 3014665300896523 := 
  lucas 3 [2, 3, 7, 13, 89, 857, 5477, 13217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr89, pr857, pr5477, pr13217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12058661203586093 : Nat.Prime 12058661203586093 := 
  lucas 2 [2, 2, 3014665300896523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3014665300896523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1652036584891294757 : Extra.Classified 1652036584891294757 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [137, 12058661203586093] ⟨pr137, pr12058661203586093, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr9551 : Nat.Prime 9551 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr83639 : Nat.Prime 83639 := 
  lucas 19 [2, 19, 31, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr669113 : Nat.Prime 669113 := 
  lucas 3 [2, 2, 2, 83639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109734533 : Nat.Prime 109734533 := 
  lucas 2 [2, 2, 41, 669113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr669113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr416991225401 : Nat.Prime 416991225401 := 
  lucas 6 [2, 2, 2, 5, 5, 19, 109734533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr19, pr109734533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1652813525429054921 : Extra.Classified 1652813525429054921 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 83, 9551, 416991225401] ⟨pr5, pr83, pr9551, pr416991225401, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr42307 : Nat.Prime 42307 := 
  lucas 3 [2, 3, 11, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr22901 : Nat.Prime 22901 := 
  lucas 2 [2, 2, 5, 5, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3435151 : Nat.Prime 3435151 := 
  lucas 3 [2, 3, 5, 5, 22901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr22901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr1895711 : Nat.Prime 1895711 := 
  lucas 17 [2, 5, 293, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr293, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3791423 : Nat.Prime 3791423 := 
  lucas 5 [2, 1895711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1895711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1653033130023593081 : Extra.Classified 1653033130023593081 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 42307, 3435151, 3791423] ⟨pr3, pr42307, pr3435151, pr3791423, trivial⟩ (by decide +kernel)⟩
theorem pr8539 : Nat.Prime 8539 := by norm_num
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6217 : Nat.Prime 6217 := by norm_num
theorem pr547097 : Nat.Prime 547097 := 
  lucas 3 [2, 2, 2, 11, 6217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr6217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1653296653483627079 : Extra.Classified 1653296653483627079 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 41, 137, 8539, 12601, 547097] ⟨pr5, pr41, pr137, pr8539, pr12601, pr547097, trivial⟩ (by decide +kernel)⟩
theorem pr21737 : Nat.Prime 21737 := 
  lucas 6 [2, 2, 2, 11, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173897 : Nat.Prime 173897 := 
  lucas 3 [2, 2, 2, 21737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr21737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr374574139 : Nat.Prime 374574139 := 
  lucas 10 [2, 3, 359, 173897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr359, pr173897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr13171 : Nat.Prime 13171 := 
  lucas 11 [2, 3, 5, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1471279727 : Nat.Prime 1471279727 := 
  lucas 5 [2, 7, 79, 101, 13171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr79, pr101, pr13171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1653310010907541183 : Extra.Classified 1653310010907541183 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 374574139, 1471279727] ⟨pr3, pr374574139, pr1471279727, trivial⟩ (by decide +kernel)⟩
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr43144561 : Nat.Prime 43144561 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 31, 1933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr31, pr1933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6709 : Nat.Prime 6709 := by norm_num
theorem pr3967 : Nat.Prime 3967 := by norm_num
theorem pr106458413 : Nat.Prime 106458413 := 
  lucas 2 [2, 2, 3967, 6709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3967, pr6709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1277500957 : Nat.Prime 1277500957 := 
  lucas 2 [2, 2, 3, 106458413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr106458413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38325028711 : Nat.Prime 38325028711 := 
  lucas 3 [2, 3, 5, 1277500957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1277500957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1653516539048490887 : Extra.Classified 1653516539048490887 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [43144561, 38325028711] ⟨pr43144561, pr38325028711, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr8893 : Nat.Prime 8893 := by norm_num
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr675122111 : Nat.Prime 675122111 := 
  lucas 11 [2, 5, 13, 2131, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr2131, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr612393815178547 : Nat.Prime 612393815178547 := 
  lucas 2 [2, 3, 17, 8893, 675122111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr8893, pr675122111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1654075694797271831 : Extra.Classified 1654075694797271831 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [37, 73, 612393815178547] ⟨pr37, pr73, pr612393815178547, trivial⟩ (by decide +kernel)⟩
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr33617 : Nat.Prime 33617 := 
  lucas 3 [2, 2, 2, 2, 11, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr350029 : Nat.Prime 350029 := 
  lucas 14 [2, 2, 3, 3, 3, 7, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3101256941 : Nat.Prime 3101256941 := 
  lucas 2 [2, 2, 5, 443, 350029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr443, pr350029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1654421874318838921 : Extra.Classified 1654421874318838921 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 2267, 33617, 3101256941] ⟨pr7, pr2267, pr33617, pr3101256941, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1947641 : Nat.Prime 1947641 := 
  lucas 12 [2, 2, 2, 5, 23, 29, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr29, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr27427 : Nat.Prime 27427 := 
  lucas 5 [2, 3, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4339 : Nat.Prime 4339 := by norm_num
theorem pr8330402711 : Nat.Prime 8330402711 := 
  lucas 7 [2, 5, 7, 4339, 27427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr4339, pr27427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16660805423 : Nat.Prime 16660805423 := 
  lucas 5 [2, 8330402711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8330402711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1654912654477716341 : Extra.Classified 1654912654477716341 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 1947641, 16660805423] ⟨pr3, pr17, pr1947641, pr16660805423, trivial⟩ (by decide +kernel)⟩
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr6911 : Nat.Prime 6911 := by norm_num
theorem pr5471 : Nat.Prime 5471 := by norm_num
theorem pr99138623251 : Nat.Prime 99138623251 := 
  lucas 2 [2, 3, 5, 5, 5, 37, 653, 5471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr37, pr653, pr5471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1656000360120293021 : Extra.Classified 1656000360120293021 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [2417, 6911, 99138623251] ⟨pr2417, pr6911, pr99138623251, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr706787 : Nat.Prime 706787 := 
  lucas 2 [2, 47, 73, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr73, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr39971 : Nat.Prime 39971 := 
  lucas 2 [2, 5, 7, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79943 : Nat.Prime 79943 := 
  lucas 5 [2, 39971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113457367667129 : Nat.Prime 113457367667129 := 
  lucas 3 [2, 2, 2, 251, 79943, 706787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr251, pr79943, pr706787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1656137195837082029 : Extra.Classified 1656137195837082029 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 1327, 113457367667129] ⟨pr11, pr1327, pr113457367667129, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr17747 : Nat.Prime 17747 := 
  lucas 2 [2, 19, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18243917 : Nat.Prime 18243917 := 
  lucas 2 [2, 2, 257, 17747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr257, pr17747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr496849 : Nat.Prime 496849 := 
  lucas 7 [2, 2, 2, 2, 3, 11, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr426296443 : Nat.Prime 426296443 := 
  lucas 2 [2, 3, 11, 13, 496849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr496849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1656568504702780267 : Extra.Classified 1656568504702780267 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 71, 18243917, 426296443] ⟨pr3, pr71, pr18243917, pr426296443, trivial⟩ (by decide +kernel)⟩
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr134344703 : Nat.Prime 134344703 := 
  lucas 5 [2, 23, 1697, 1721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1697, pr1721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14794038694361 : Nat.Prime 14794038694361 := 
  lucas 3 [2, 2, 2, 5, 2753, 134344703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr2753, pr134344703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47340923821955201 : Nat.Prime 47340923821955201 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 14794038694361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr14794038694361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1656932333768432291 : Extra.Classified 1656932333768432291 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 47340923821955201] ⟨pr5, pr7, pr47340923821955201, trivial⟩ (by decide +kernel)⟩
theorem pr2757889 : Nat.Prime 2757889 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr124016752553 : Nat.Prime 124016752553 := 
  lucas 3 [2, 2, 2, 7, 11, 73, 2757889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr11, pr73, pr2757889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr4859720465541859 : Nat.Prime 4859720465541859 := 
  lucas 2 [2, 3, 3, 7, 311, 124016752553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr311, pr124016752553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1657164678749775967 : Extra.Classified 1657164678749775967 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 31, 4859720465541859] ⟨pr11, pr31, pr4859720465541859, trivial⟩ (by decide +kernel)⟩
theorem pr3527 : Nat.Prime 3527 := by norm_num
theorem pr31249 : Nat.Prime 31249 := 
  lucas 23 [2, 2, 2, 2, 3, 3, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr855781 : Nat.Prime 855781 := 
  lucas 6 [2, 2, 3, 5, 17, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59904671 : Nat.Prime 59904671 := 
  lucas 13 [2, 5, 7, 855781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr855781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1657204074924664891 : Extra.Classified 1657204074924664891 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [251, 3527, 31249, 59904671] ⟨pr251, pr3527, pr31249, pr59904671, trivial⟩ (by decide +kernel)⟩
theorem pr447877 : Nat.Prime 447877 := 
  lucas 2 [2, 2, 3, 3, 3, 11, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr11, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr81931 : Nat.Prime 81931 := 
  lucas 3 [2, 3, 5, 2731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr819311 : Nat.Prime 819311 := 
  lucas 11 [2, 5, 81931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr81931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9533 : Nat.Prime 9533 := by norm_num
theorem pr4518643 : Nat.Prime 4518643 := 
  lucas 2 [2, 3, 79, 9533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr9533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1658118546516362449 : Extra.Classified 1658118546516362449 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [447877, 819311, 4518643] ⟨pr447877, pr819311, pr4518643, trivial⟩ (by decide +kernel)⟩
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr27101021 : Nat.Prime 27101021 := 
  lucas 2 [2, 2, 5, 37, 53, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr53, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162606127 : Nat.Prime 162606127 := 
  lucas 5 [2, 3, 27101021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27101021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr378289 : Nat.Prime 378289 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 37, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr37, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11348671 : Nat.Prime 11348671 := 
  lucas 12 [2, 3, 5, 378289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr378289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2042760781 : Nat.Prime 2042760781 := 
  lucas 2 [2, 2, 3, 3, 5, 11348671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11348671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1660827094929534127 : Extra.Classified 1660827094929534127 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 162606127, 2042760781] ⟨pr5, pr162606127, pr2042760781, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr45677 : Nat.Prime 45677 := 
  lucas 2 [2, 2, 19, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr11467 : Nat.Prime 11467 := 
  lucas 5 [2, 3, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211543217 : Nat.Prime 211543217 := 
  lucas 3 [2, 2, 2, 2, 1153, 11467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1153, pr11467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1661929124642733487 : Extra.Classified 1661929124642733487 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 41, 839, 45677, 211543217] ⟨pr5, pr41, pr839, pr45677, pr211543217, trivial⟩ (by decide +kernel)⟩
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr22453 : Nat.Prime 22453 := 
  lucas 5 [2, 2, 3, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1032839 : Nat.Prime 1032839 := 
  lucas 11 [2, 23, 22453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr22453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr64871 : Nat.Prime 64871 := 
  lucas 7 [2, 5, 13, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33473437 : Nat.Prime 33473437 := 
  lucas 2 [2, 2, 3, 43, 64871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr64871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237721687154993269 : Nat.Prime 237721687154993269 := 
  lucas 6 [2, 2, 3, 3, 191, 1032839, 33473437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr191, pr1032839, pr33473437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1664051810084952887 : Extra.Classified 1664051810084952887 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 237721687154993269] ⟨pr7, pr237721687154993269, trivial⟩ (by decide +kernel)⟩
theorem pr3430771 : Nat.Prime 3430771 := 
  lucas 3 [2, 3, 5, 7, 17, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr17, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41169253 : Nat.Prime 41169253 := 
  lucas 2 [2, 2, 3, 3430771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3430771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50417 : Nat.Prime 50417 := 
  lucas 3 [2, 2, 2, 2, 23, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr79347192375136229 : Nat.Prime 79347192375136229 := 
  lucas 2 [2, 2, 19, 503, 50417, 41169253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr503, pr50417, pr41169253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1666291039877861833 : Extra.Classified 1666291039877861833 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 79347192375136229] ⟨pr3, pr7, pr79347192375136229, trivial⟩ (by decide +kernel)⟩
theorem pr2963 : Nat.Prime 2963 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr103947967 : Nat.Prime 103947967 := 
  lucas 5 [2, 3, 3, 1949, 2963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1949, pr2963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6569 : Nat.Prime 6569 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr16038660193 : Nat.Prime 16038660193 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 29, 877, 6569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr877, pr6569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1667186120466177887 : Extra.Classified 1667186120466177887 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [103947967, 16038660193] ⟨pr103947967, pr16038660193, trivial⟩ (by decide +kernel)⟩
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr898067 : Nat.Prime 898067 := 
  lucas 2 [2, 13, 13, 2657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr2657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr19709 : Nat.Prime 19709 := 
  lucas 2 [2, 2, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr8076432857 : Nat.Prime 8076432857 := 
  lucas 3 [2, 2, 2, 181, 283, 19709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr181, pr283, pr19709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1857579557111 : Nat.Prime 1857579557111 := 
  lucas 11 [2, 5, 23, 8076432857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr8076432857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1668230900116004441 : Extra.Classified 1668230900116004441 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [898067, 1857579557111] ⟨pr898067, pr1857579557111, trivial⟩ (by decide +kernel)⟩
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr228131 : Nat.Prime 228131 := 
  lucas 2 [2, 5, 7, 3259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr3259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15512909 : Nat.Prime 15512909 := 
  lucas 3 [2, 2, 17, 228131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr228131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217180727 : Nat.Prime 217180727 := 
  lucas 5 [2, 7, 15512909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr15512909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15377 : Nat.Prime 15377 := 
  lucas 3 [2, 2, 2, 2, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12393863 : Nat.Prime 12393863 := 
  lucas 5 [2, 13, 31, 15377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr15377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247877261 : Nat.Prime 247877261 := 
  lucas 2 [2, 2, 5, 12393863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr12393863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1668859076273212181 : Extra.Classified 1668859076273212181 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 217180727, 247877261] ⟨pr31, pr217180727, pr247877261, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr2340521 : Nat.Prime 2340521 := 
  lucas 6 [2, 2, 2, 5, 7, 13, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr13, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37488784883923 : Nat.Prime 37488784883923 := 
  lucas 3 [2, 3, 3, 197, 4517, 2340521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr197, pr4517, pr2340521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47685734372350057 : Nat.Prime 47685734372350057 := 
  lucas 10 [2, 2, 2, 3, 53, 37488784883923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53, pr37488784883923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1669000703032252507 : Extra.Classified 1669000703032252507 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 47685734372350057] ⟨pr5, pr7, pr47685734372350057, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1652036584891294757, 1652813525429054921, 1653033130023593081, 1653296653483627079, 1653310010907541183, 1653516539048490887, 1654075694797271831, 1654421874318838921, 1654912654477716341, 1656000360120293021, 1656137195837082029, 1656568504702780267, 1656932333768432291, 1657164678749775967, 1657204074924664891, 1658118546516362449, 1660827094929534127, 1661929124642733487, 1664051810084952887, 1666291039877861833, 1667186120466177887, 1668230900116004441, 1668859076273212181, 1669000703032252507]
theorem checked : Safe Extra.Classified entries :=
  cons item1652036584891294757 (
  cons item1652813525429054921 (
  cons item1653033130023593081 (
  cons item1653296653483627079 (
  cons item1653310010907541183 (
  cons item1653516539048490887 (
  cons item1654075694797271831 (
  cons item1654421874318838921 (
  cons item1654912654477716341 (
  cons item1656000360120293021 (
  cons item1656137195837082029 (
  cons item1656568504702780267 (
  cons item1656932333768432291 (
  cons item1657164678749775967 (
  cons item1657204074924664891 (
  cons item1658118546516362449 (
  cons item1660827094929534127 (
  cons item1661929124642733487 (
  cons item1664051810084952887 (
  cons item1666291039877861833 (
  cons item1667186120466177887 (
  cons item1668230900116004441 (
  cons item1668859076273212181 (
  cons item1669000703032252507 (nil))))))))))))))))))))))))
end Sieve.Check15b98
