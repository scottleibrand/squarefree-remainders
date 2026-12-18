import Extra
namespace Sieve.Check15b114
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr204511 : Nat.Prime 204511 := 
  lucas 6 [2, 3, 5, 17, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84323975521 : Nat.Prime 84323975521 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 5, 859, 204511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr859, pr204511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1517831559379 : Nat.Prime 1517831559379 := 
  lucas 2 [2, 3, 3, 84323975521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr84323975521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1873215122860439689 : Extra.Classified 1873215122860439689 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [211, 5849, 1517831559379] ⟨pr211, pr5849, pr1517831559379, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr32676313 : Nat.Prime 32676313 := 
  lucas 7 [2, 2, 2, 3, 17, 283, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr283, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326763131 : Nat.Prime 326763131 := 
  lucas 2 [2, 5, 32676313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr32676313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr24551 : Nat.Prime 24551 := 
  lucas 7 [2, 5, 5, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr1147071823 : Nat.Prime 1147071823 := 
  lucas 33 [2, 3, 13, 599, 24551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr599, pr24551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1874103901826790089 : Extra.Classified 1874103901826790089 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 326763131, 1147071823] ⟨pr5, pr326763131, pr1147071823, trivial⟩ (by decide +kernel)⟩
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr254249 : Nat.Prime 254249 := 
  lucas 3 [2, 2, 2, 61, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr61, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr113147 : Nat.Prime 113147 := 
  lucas 2 [2, 11, 37, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr37, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1480867937 : Nat.Prime 1480867937 := 
  lucas 3 [2, 2, 2, 2, 2, 409, 113147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr409, pr113147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr7374722326261 : Nat.Prime 7374722326261 := 
  lucas 2 [2, 2, 3, 5, 83, 1480867937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr83, pr1480867937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1875015776729532991 : Extra.Classified 1875015776729532991 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [254249, 7374722326261] ⟨pr254249, pr7374722326261, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4735121 : Nat.Prime 4735121 := 
  lucas 6 [2, 2, 2, 2, 5, 13, 29, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr29, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9470243 : Nat.Prime 9470243 := 
  lucas 2 [2, 4735121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4735121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr982099 : Nat.Prime 982099 := 
  lucas 3 [2, 3, 3, 3, 13, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1302100265207981 : Nat.Prime 1302100265207981 := 
  lucas 3 [2, 2, 5, 7, 982099, 9470243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr982099, pr9470243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr625008127299830881 : Nat.Prime 625008127299830881 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 1302100265207981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr1302100265207981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1875024381899496739 : Extra.Classified 1875024381899496739 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 625008127299830881] ⟨pr3, pr625008127299830881, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr26041 : Nat.Prime 26041 := 
  lucas 13 [2, 2, 2, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr572903 : Nat.Prime 572903 := 
  lucas 5 [2, 11, 26041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr26041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr6204539491 : Nat.Prime 6204539491 := 
  lucas 3 [2, 3, 5, 19, 19, 572903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr19, pr572903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1875460676771520479 : Extra.Classified 1875460676771520479 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 73, 269, 733, 6204539491] ⟨pr3, pr7, pr73, pr269, pr733, pr6204539491, trivial⟩ (by decide +kernel)⟩
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr17491 : Nat.Prime 17491 := 
  lucas 3 [2, 3, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr561277 : Nat.Prime 561277 := 
  lucas 5 [2, 2, 3, 3, 3, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7834202213587 : Nat.Prime 7834202213587 := 
  lucas 3 [2, 3, 7, 19, 17491, 561277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr17491, pr561277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1875656859774802337 : Extra.Classified 1875656859774802337 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [19, 12601, 7834202213587] ⟨pr19, pr12601, pr7834202213587, trivial⟩ (by decide +kernel)⟩
theorem pr7451 : Nat.Prime 7451 := by norm_num
theorem pr89413 : Nat.Prime 89413 := 
  lucas 2 [2, 2, 3, 7451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr8363 : Nat.Prime 8363 := by norm_num
theorem pr167261 : Nat.Prime 167261 := 
  lucas 2 [2, 2, 5, 8363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr8363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2999141268467 : Nat.Prime 2999141268467 := 
  lucas 2 [2, 7, 797, 1607, 167261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr797, pr1607, pr167261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1877135527662079099 : Extra.Classified 1877135527662079099 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 89413, 2999141268467] ⟨pr7, pr89413, pr2999141268467, trivial⟩ (by decide +kernel)⟩
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr27983 : Nat.Prime 27983 := 
  lucas 5 [2, 17, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167899 : Nat.Prime 167899 := 
  lucas 3 [2, 3, 27983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1985456380499 : Nat.Prime 1985456380499 := 
  lucas 2 [2, 17, 17, 41, 499, 167899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr41, pr499, pr167899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1877155691311922071 : Extra.Classified 1877155691311922071 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 83, 3797, 1985456380499] ⟨pr3, pr83, pr3797, pr1985456380499, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr511243 : Nat.Prime 511243 := 
  lucas 2 [2, 3, 139, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr37171 : Nat.Prime 37171 := 
  lucas 3 [2, 3, 3, 5, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26094043 : Nat.Prime 26094043 := 
  lucas 2 [2, 3, 3, 3, 13, 37171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr37171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr3672005919047 : Nat.Prime 3672005919047 := 
  lucas 5 [2, 71, 991, 26094043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr991, pr26094043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1877287322071345423 : Extra.Classified 1877287322071345423 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [511243, 3672005919047] ⟨pr511243, pr3672005919047, trivial⟩ (by decide +kernel)⟩
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr64709 : Nat.Prime 64709 := 
  lucas 3 [2, 2, 7, 2311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr55565471281153 : Nat.Prime 55565471281153 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 67, 149, 64709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr67, pr149, pr64709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1879057542314751257 : Extra.Classified 1879057542314751257 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 4831, 55565471281153] ⟨pr7, pr4831, pr55565471281153, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr13511521 : Nat.Prime 13511521 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 3, 5, 11, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr54583 : Nat.Prime 54583 := 
  lucas 5 [2, 3, 11, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1168731197 : Nat.Prime 1168731197 := 
  lucas 2 [2, 2, 53, 101, 54583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr101, pr54583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1879168997282872187 : Extra.Classified 1879168997282872187 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 17, 13511521, 1168731197] ⟨pr7, pr17, pr13511521, pr1168731197, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr11443 : Nat.Prime 11443 := 
  lucas 2 [2, 3, 1907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68659 : Nat.Prime 68659 := 
  lucas 2 [2, 3, 11443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr148061 : Nat.Prime 148061 := 
  lucas 2 [2, 2, 5, 11, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3651851998527169 : Nat.Prime 3651851998527169 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 1871, 68659, 148061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr1871, pr68659, pr148061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1880703779241492067 : Extra.Classified 1880703779241492067 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 103, 3651851998527169] ⟨pr5, pr103, pr3651851998527169, trivial⟩ (by decide +kernel)⟩
theorem pr16763 : Nat.Prime 16763 := 
  lucas 2 [2, 17, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr13627 : Nat.Prime 13627 := 
  lucas 2 [2, 3, 3, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr53772143 : Nat.Prime 53772143 := 
  lucas 5 [2, 1973, 13627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1973, pr13627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645265717 : Nat.Prime 645265717 := 
  lucas 5 [2, 2, 3, 53772143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr53772143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64899535284427 : Nat.Prime 64899535284427 := 
  lucas 2 [2, 3, 16763, 645265717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr16763, pr645265717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1881113030219124787 : Extra.Classified 1881113030219124787 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 11, 17, 31, 64899535284427] ⟨pr5, pr11, pr17, pr31, pr64899535284427, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr52627 : Nat.Prime 52627 := 
  lucas 3 [2, 3, 7, 7, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6053 : Nat.Prime 6053 := by norm_num
theorem pr6581 : Nat.Prime 6581 := by norm_num
theorem pr956035033 : Nat.Prime 956035033 := 
  lucas 5 [2, 2, 2, 3, 6053, 6581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr6053, pr6581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1881866702262290521 : Extra.Classified 1881866702262290521 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [113, 331, 52627, 956035033] ⟨pr113, pr331, pr52627, pr956035033, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr4051 : Nat.Prime 4051 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4569529 : Nat.Prime 4569529 := 
  lucas 11 [2, 2, 2, 3, 47, 4051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr4051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7723351 : Nat.Prime 7723351 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 5, 1907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr5, pr1907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141168305486717 : Nat.Prime 141168305486717 := 
  lucas 2 [2, 2, 4569529, 7723351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4569529, pr7723351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1882479353665371707 : Extra.Classified 1882479353665371707 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 127, 141168305486717] ⟨pr3, pr5, pr7, pr127, pr141168305486717, trivial⟩ (by decide +kernel)⟩
theorem pr4261 : Nat.Prime 4261 := by norm_num
theorem pr51133 : Nat.Prime 51133 := 
  lucas 2 [2, 2, 3, 4261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1954899983 : Nat.Prime 1954899983 := 
  lucas 10 [2, 7, 7, 59, 199, 1699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr59, pr199, pr1699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1884144170758601459 : Extra.Classified 1884144170758601459 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 61, 103, 51133, 1954899983] ⟨pr3, pr61, pr103, pr51133, pr1954899983, trivial⟩ (by decide +kernel)⟩
theorem pr152501 : Nat.Prime 152501 := 
  lucas 2 [2, 2, 5, 5, 5, 5, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6405043 : Nat.Prime 6405043 := 
  lucas 2 [2, 3, 7, 152501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr152501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr6037 : Nat.Prime 6037 := by norm_num
theorem pr18533591 : Nat.Prime 18533591 := 
  lucas 13 [2, 5, 307, 6037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr307, pr6037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr628205103108493597 : Nat.Prime 628205103108493597 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 7, 6405043, 18533591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr7, pr6405043, pr18533591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1884615309325484887 : Extra.Classified 1884615309325484887 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 628205103108493597] ⟨pr3, pr628205103108493597, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr25409 : Nat.Prime 25409 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12552047 : Nat.Prime 12552047 := 
  lucas 5 [2, 13, 19, 25409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr25409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4872654437213 : Nat.Prime 4872654437213 := 
  lucas 2 [2, 2, 107, 907, 12552047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr107, pr907, pr12552047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1885049713543532827 : Extra.Classified 1885049713543532827 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [59, 79, 83, 4872654437213] ⟨pr59, pr79, pr83, pr4872654437213, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr10289 : Nat.Prime 10289 := 
  lucas 3 [2, 2, 2, 2, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr595197763331 : Nat.Prime 595197763331 := 
  lucas 2 [2, 5, 19, 251, 1213, 10289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr251, pr1213, pr10289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28569492639889 : Nat.Prime 28569492639889 := 
  lucas 14 [2, 2, 2, 2, 3, 595197763331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr595197763331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1885415097276834667 : Nat.Prime 1885415097276834667 := 
  lucas 3 [2, 3, 17, 647, 28569492639889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr647, pr28569492639889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1885415097276834923 : Extra.Classified 1885415097276834923 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1885415097276834667] ⟨pr1885415097276834667, trivial⟩ (by decide +kernel)⟩
theorem pr20807 : Nat.Prime 20807 := 
  lucas 5 [2, 101, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr3351674789 : Nat.Prime 3351674789 := 
  lucas 10 [2, 2, 7, 11, 523, 20807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr523, pr20807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6703349579 : Nat.Prime 6703349579 := 
  lucas 2 [2, 3351674789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3351674789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr512819649492659 : Nat.Prime 512819649492659 := 
  lucas 2 [2, 29, 1319, 6703349579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr1319, pr6703349579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1886663490483500653 : Extra.Classified 1886663490483500653 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 283, 512819649492659] ⟨pr13, pr283, pr512819649492659, trivial⟩ (by decide +kernel)⟩
theorem pr31513 : Nat.Prime 31513 := 
  lucas 7 [2, 2, 2, 3, 13, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr86534699 : Nat.Prime 86534699 := 
  lucas 2 [2, 1373, 31513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1373, pr31513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173069399 : Nat.Prime 173069399 := 
  lucas 41 [2, 86534699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr86534699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr21315919458437 : Nat.Prime 21315919458437 := 
  lucas 2 [2, 2, 41, 751, 173069399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr751, pr173069399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269731644827061799 : Nat.Prime 269731644827061799 := 
  lucas 6 [2, 3, 3, 19, 37, 21315919458437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr37, pr21315919458437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1888121513789432849 : Extra.Classified 1888121513789432849 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 269731644827061799] ⟨pr7, pr269731644827061799, trivial⟩ (by decide +kernel)⟩
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr20707 : Nat.Prime 20707 := 
  lucas 5 [2, 3, 7, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6829 : Nat.Prime 6829 := by norm_num
theorem pr1502381 : Nat.Prime 1502381 := 
  lucas 3 [2, 2, 5, 11, 6829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr6829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1888683099896720857 : Extra.Classified 1888683099896720857 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 1103, 2621, 20707, 1502381] ⟨pr3, pr7, pr1103, pr2621, pr20707, pr1502381, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr2525363 : Nat.Prime 2525363 := 
  lucas 2 [2, 7, 7, 73, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr73, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823268339 : Nat.Prime 823268339 := 
  lucas 2 [2, 163, 2525363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr2525363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304395235661861 : Nat.Prime 304395235661861 := 
  lucas 2 [2, 2, 5, 7, 19, 139, 823268339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr19, pr139, pr823268339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1888772437281848017 : Extra.Classified 1888772437281848017 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 17, 73, 304395235661861] ⟨pr5, pr17, pr73, pr304395235661861, trivial⟩ (by decide +kernel)⟩
theorem pr8009 : Nat.Prime 8009 := by norm_num
theorem pr85071599 : Nat.Prime 85071599 := 
  lucas 7 [2, 47, 113, 8009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr113, pr8009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr17581 : Nat.Prime 17581 := 
  lucas 10 [2, 2, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281297 : Nat.Prime 281297 := 
  lucas 3 [2, 2, 2, 2, 17581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541778023 : Nat.Prime 541778023 := 
  lucas 6 [2, 3, 3, 107, 281297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr107, pr281297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1889686831506419873 : Extra.Classified 1889686831506419873 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [41, 85071599, 541778023] ⟨pr41, pr85071599, pr541778023, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1873215122860439689, 1874103901826790089, 1875015776729532991, 1875024381899496739, 1875460676771520479, 1875656859774802337, 1877135527662079099, 1877155691311922071, 1877287322071345423, 1879057542314751257, 1879168997282872187, 1880703779241492067, 1881113030219124787, 1881866702262290521, 1882479353665371707, 1884144170758601459, 1884615309325484887, 1885049713543532827, 1885415097276834923, 1886663490483500653, 1888121513789432849, 1888683099896720857, 1888772437281848017, 1889686831506419873]
theorem checked : Safe Extra.Classified entries :=
  cons item1873215122860439689 (
  cons item1874103901826790089 (
  cons item1875015776729532991 (
  cons item1875024381899496739 (
  cons item1875460676771520479 (
  cons item1875656859774802337 (
  cons item1877135527662079099 (
  cons item1877155691311922071 (
  cons item1877287322071345423 (
  cons item1879057542314751257 (
  cons item1879168997282872187 (
  cons item1880703779241492067 (
  cons item1881113030219124787 (
  cons item1881866702262290521 (
  cons item1882479353665371707 (
  cons item1884144170758601459 (
  cons item1884615309325484887 (
  cons item1885049713543532827 (
  cons item1885415097276834923 (
  cons item1886663490483500653 (
  cons item1888121513789432849 (
  cons item1888683099896720857 (
  cons item1888772437281848017 (
  cons item1889686831506419873 (nil))))))))))))))))))))))))
end Sieve.Check15b114
