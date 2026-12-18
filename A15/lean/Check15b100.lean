import Extra
namespace Sieve.Check15b100
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr75269 : Nat.Prime 75269 := 
  lucas 2 [2, 2, 31, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2729497 : Nat.Prime 2729497 := 
  lucas 5 [2, 2, 2, 3, 7, 7, 11, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr11, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr561601593715455239 : Nat.Prime 561601593715455239 := 
  lucas 7 [2, 11, 17, 7309, 75269, 2729497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr7309, pr75269, pr2729497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1684804781146365733 : Extra.Classified 1684804781146365733 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 561601593715455239] ⟨pr3, pr561601593715455239, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr3863 : Nat.Prime 3863 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr5440189 : Nat.Prime 5440189 := 
  lucas 10 [2, 2, 3, 13, 43, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr43, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1685297139215927231 : Extra.Classified 1685297139215927231 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 11, 37, 157, 251, 3863, 5440189] ⟨pr5, pr11, pr37, pr157, pr251, pr3863, pr5440189, trivial⟩ (by decide +kernel)⟩
theorem pr5419 : Nat.Prime 5419 := by norm_num
theorem pr8713 : Nat.Prime 8713 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr56836957 : Nat.Prime 56836957 := 
  lucas 2 [2, 2, 3, 11, 23, 97, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr23, pr97, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35693608997 : Nat.Prime 35693608997 := 
  lucas 2 [2, 2, 157, 56836957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr157, pr56836957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1685300411919275887 : Extra.Classified 1685300411919275887 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5419, 8713, 35693608997] ⟨pr5419, pr8713, pr35693608997, trivial⟩ (by decide +kernel)⟩
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr5879 : Nat.Prime 5879 := by norm_num
theorem pr8467 : Nat.Prime 8467 := by norm_num
theorem pr304813 : Nat.Prime 304813 := 
  lucas 2 [2, 2, 3, 3, 8467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr8467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr15266863919 : Nat.Prime 15266863919 := 
  lucas 13 [2, 79, 317, 304813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr317, pr304813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1685308848481723889 : Extra.Classified 1685308848481723889 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 11, 569, 5879, 15266863919] ⟨pr3, pr11, pr569, pr5879, pr15266863919, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr14498233 : Nat.Prime 14498233 := 
  lucas 5 [2, 2, 2, 3, 7, 211, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr211, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr45126703 : Nat.Prime 45126703 := 
  lucas 13 [2, 3, 3, 61, 73, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr73, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5054190737 : Nat.Prime 5054190737 := 
  lucas 5 [2, 2, 2, 2, 7, 45126703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr45126703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1685367203423758607 : Extra.Classified 1685367203423758607 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [23, 14498233, 5054190737] ⟨pr23, pr14498233, pr5054190737, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr170383 : Nat.Prime 170383 := 
  lucas 3 [2, 3, 73, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr116771989051 : Nat.Prime 116771989051 := 
  lucas 11 [2, 3, 3, 5, 5, 1523, 170383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr1523, pr170383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70269646307242169 : Nat.Prime 70269646307242169 := 
  lucas 3 [2, 2, 2, 19, 37, 107, 116771989051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr37, pr107, pr116771989051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1686471511373812057 : Nat.Prime 1686471511373812057 := 
  lucas 5 [2, 2, 2, 3, 70269646307242169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr70269646307242169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1686471511373813081 : Extra.Classified 1686471511373813081 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1686471511373812057] ⟨pr1686471511373812057, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr6263 : Nat.Prime 6263 := by norm_num
theorem pr12527 : Nat.Prime 12527 := 
  lucas 5 [2, 6263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9345143 : Nat.Prime 9345143 := 
  lucas 5 [2, 373, 12527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr373, pr12527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr5738814935729 : Nat.Prime 5738814935729 := 
  lucas 3 [2, 2, 2, 2, 7, 5483, 9345143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr5483, pr9345143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11477629871459 : Nat.Prime 11477629871459 := 
  lucas 2 [2, 5738814935729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5738814935729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1687934681786374933 : Extra.Classified 1687934681786374933 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 47, 149, 11477629871459] ⟨pr3, pr7, pr47, pr149, pr11477629871459, trivial⟩ (by decide +kernel)⟩
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr78643 : Nat.Prime 78643 := 
  lucas 11 [2, 3, 3, 17, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12268309 : Nat.Prime 12268309 := 
  lucas 2 [2, 2, 3, 13, 78643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr78643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr116720691827 : Nat.Prime 116720691827 := 
  lucas 2 [2, 67, 71, 12268309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr71, pr12268309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1688214821188557433 : Extra.Classified 1688214821188557433 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 79, 5231, 116720691827] ⟨pr5, pr7, pr79, pr5231, pr116720691827, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1082321 : Nat.Prime 1082321 := 
  lucas 15 [2, 2, 2, 2, 5, 83, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr83, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8658569 : Nat.Prime 8658569 := 
  lucas 3 [2, 2, 2, 1082321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1082321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr329025623 : Nat.Prime 329025623 := 
  lucas 5 [2, 19, 8658569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr8658569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1710379861 : Nat.Prime 1710379861 := 
  lucas 13 [2, 2, 3, 5, 7, 17, 421, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr17, pr421, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1688276397996536233 : Extra.Classified 1688276397996536233 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 329025623, 1710379861] ⟨pr3, pr329025623, pr1710379861, trivial⟩ (by decide +kernel)⟩
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr133723 : Nat.Prime 133723 := 
  lucas 2 [2, 3, 3, 17, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr969827707 : Nat.Prime 969827707 := 
  lucas 2 [2, 3, 3, 23, 881, 2659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr881, pr2659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1689449099323599371 : Extra.Classified 1689449099323599371 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 1861, 133723, 969827707] ⟨pr7, pr1861, pr133723, pr969827707, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr11677 : Nat.Prime 11677 := 
  lucas 2 [2, 2, 3, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr6433181 : Nat.Prime 6433181 := 
  lucas 2 [2, 2, 5, 13, 109, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr109, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr22500757 : Nat.Prime 22500757 := 
  lucas 2 [2, 2, 3, 3, 617, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr617, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1690262593115185021 : Extra.Classified 1690262593115185021 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [11677, 6433181, 22500757] ⟨pr11677, pr6433181, pr22500757, trivial⟩ (by decide +kernel)⟩
theorem pr20641 : Nat.Prime 20641 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5443 : Nat.Prime 5443 := by norm_num
theorem pr9479 : Nat.Prime 9479 := by norm_num
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr563734363463629951 : Nat.Prime 563734363463629951 := 
  lucas 13 [2, 3, 5, 5, 3529, 5443, 9479, 20641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr3529, pr5443, pr9479, pr20641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1691203090390889917 : Extra.Classified 1691203090390889917 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 563734363463629951] ⟨pr3, pr563734363463629951, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr34061 : Nat.Prime 34061 := 
  lucas 2 [2, 2, 5, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4861 : Nat.Prime 4861 := by norm_num
theorem pr4026675070721 : Nat.Prime 4026675070721 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 19, 4861, 34061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr19, pr4861, pr34061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr564016377155890471 : Nat.Prime 564016377155890471 := 
  lucas 7 [2, 3, 5, 7, 23, 29, 4026675070721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr23, pr29, pr4026675070721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1692049131467671421 : Extra.Classified 1692049131467671421 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 564016377155890471] ⟨pr3, pr564016377155890471, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr5573 : Nat.Prime 5573 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr21377 : Nat.Prime 21377 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5953 : Nat.Prime 5953 := by norm_num
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr32062859 : Nat.Prime 32062859 := 
  lucas 2 [2, 2693, 5953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2693, pr5953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1692161351619739373 : Extra.Classified 1692161351619739373 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [443, 5573, 21377, 32062859] ⟨pr443, pr5573, pr21377, pr32062859, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr15013 : Nat.Prime 15013 := 
  lucas 2 [2, 2, 3, 3, 3, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10809361 : Nat.Prime 10809361 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 15013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr15013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr13451 : Nat.Prime 13451 := 
  lucas 2 [2, 5, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26903 : Nat.Prime 26903 := 
  lucas 5 [2, 13451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1744825433899 : Nat.Prime 1744825433899 := 
  lucas 2 [2, 3, 26903, 10809361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr26903, pr10809361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr5775372186205691 : Nat.Prime 5775372186205691 := 
  lucas 2 [2, 5, 331, 1744825433899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr331, pr1744825433899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1692184050558271559 : Extra.Classified 1692184050558271559 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [293, 5775372186205691] ⟨pr293, pr5775372186205691, trivial⟩ (by decide +kernel)⟩
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr6361 : Nat.Prime 6361 := by norm_num
theorem pr63611 : Nat.Prime 63611 := 
  lucas 2 [2, 5, 6361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr764985887 : Nat.Prime 764985887 := 
  lucas 5 [2, 7, 859, 63611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr859, pr63611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12403481171819 : Nat.Prime 12403481171819 := 
  lucas 2 [2, 11, 11, 67, 764985887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr67, pr764985887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1692814706848687349 : Extra.Classified 1692814706848687349 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 67, 97, 12403481171819] ⟨pr3, pr7, pr67, pr97, pr12403481171819, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr3313 : Nat.Prime 3313 := by norm_num
theorem pr16439107 : Nat.Prime 16439107 := 
  lucas 2 [2, 3, 827, 3313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr827, pr3313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr92899 : Nat.Prime 92899 := 
  lucas 7 [2, 3, 3, 13, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6866908283 : Nat.Prime 6866908283 := 
  lucas 2 [2, 13, 2843, 92899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr2843, pr92899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1693287600351349223 : Extra.Classified 1693287600351349223 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 16439107, 6866908283] ⟨pr3, pr5, pr16439107, pr6866908283, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr90281 : Nat.Prime 90281 := 
  lucas 3 [2, 2, 2, 5, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr180563 : Nat.Prime 180563 := 
  lucas 2 [2, 90281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr90281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1161091 : Nat.Prime 1161091 := 
  lucas 10 [2, 3, 3, 5, 7, 19, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr19, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181130197 : Nat.Prime 181130197 := 
  lucas 2 [2, 2, 3, 13, 1161091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1161091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr564560817816845683 : Nat.Prime 564560817816845683 := 
  lucas 2 [2, 3, 3, 7, 137, 180563, 181130197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr137, pr180563, pr181130197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1693682453450537057 : Extra.Classified 1693682453450537057 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 564560817816845683] ⟨pr3, pr564560817816845683, trivial⟩ (by decide +kernel)⟩
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr5807 : Nat.Prime 5807 := by norm_num
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr4703 : Nat.Prime 4703 := by norm_num
theorem pr7458959 : Nat.Prime 7458959 := 
  lucas 7 [2, 13, 61, 4703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr61, pr4703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1693920140524751339 : Extra.Classified 1693920140524751339 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 1237, 5807, 6323, 7458959] ⟨pr5, pr1237, pr5807, pr6323, pr7458959, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr6972811 : Nat.Prime 6972811 := 
  lucas 3 [2, 3, 5, 13, 19, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr19, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19021828409 : Nat.Prime 19021828409 := 
  lucas 3 [2, 2, 2, 11, 31, 6972811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr31, pr6972811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84685180076869 : Nat.Prime 84685180076869 := 
  lucas 2 [2, 2, 3, 7, 53, 19021828409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr53, pr19021828409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1696413527299839809 : Nat.Prime 1696413527299839809 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 313, 84685180076869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr313, pr84685180076869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1696413527299839937 : Extra.Classified 1696413527299839937 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1696413527299839809] ⟨pr1696413527299839809, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr14087 : Nat.Prime 14087 := 
  lucas 5 [2, 7043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr1505374763 : Nat.Prime 1505374763 := 
  lucas 2 [2, 389, 1123, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr389, pr1123, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45161242891 : Nat.Prime 45161242891 := 
  lucas 2 [2, 3, 5, 1505374763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1505374763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1696709205090915887 : Extra.Classified 1696709205090915887 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 127, 14087, 45161242891] ⟨pr3, pr7, pr127, pr14087, pr45161242891, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr9587 : Nat.Prime 9587 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1286071 : Nat.Prime 1286071 := 
  lucas 3 [2, 3, 5, 163, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr163, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28293563 : Nat.Prime 28293563 := 
  lucas 2 [2, 11, 1286071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1286071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3225466183 : Nat.Prime 3225466183 := 
  lucas 3 [2, 3, 19, 28293563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr28293563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1699286576721227309 : Extra.Classified 1699286576721227309 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [179, 307, 9587, 3225466183] ⟨pr179, pr307, pr9587, pr3225466183, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr56247889 : Nat.Prime 56247889 := 
  lucas 7 [2, 2, 2, 2, 3, 31, 103, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr103, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr6329 : Nat.Prime 6329 := by norm_num
theorem pr451207069 : Nat.Prime 451207069 := 
  lucas 2 [2, 2, 3, 13, 457, 6329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr457, pr6329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1700422823919532871 : Extra.Classified 1700422823919532871 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [67, 56247889, 451207069] ⟨pr67, pr56247889, pr451207069, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr47881 : Nat.Prime 47881 := 
  lucas 29 [2, 2, 2, 3, 3, 5, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr478811 : Nat.Prime 478811 := 
  lucas 2 [2, 5, 47881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137897569 : Nat.Prime 137897569 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 478811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr478811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1700460449531919553 : Extra.Classified 1700460449531919553 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 149, 173, 241, 397, 137897569] ⟨pr5, pr149, pr173, pr241, pr397, pr137897569, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1684804781146365733, 1685297139215927231, 1685300411919275887, 1685308848481723889, 1685367203423758607, 1686471511373813081, 1687934681786374933, 1688214821188557433, 1688276397996536233, 1689449099323599371, 1690262593115185021, 1691203090390889917, 1692049131467671421, 1692161351619739373, 1692184050558271559, 1692814706848687349, 1693287600351349223, 1693682453450537057, 1693920140524751339, 1696413527299839937, 1696709205090915887, 1699286576721227309, 1700422823919532871, 1700460449531919553]
theorem checked : Safe Extra.Classified entries :=
  cons item1684804781146365733 (
  cons item1685297139215927231 (
  cons item1685300411919275887 (
  cons item1685308848481723889 (
  cons item1685367203423758607 (
  cons item1686471511373813081 (
  cons item1687934681786374933 (
  cons item1688214821188557433 (
  cons item1688276397996536233 (
  cons item1689449099323599371 (
  cons item1690262593115185021 (
  cons item1691203090390889917 (
  cons item1692049131467671421 (
  cons item1692161351619739373 (
  cons item1692184050558271559 (
  cons item1692814706848687349 (
  cons item1693287600351349223 (
  cons item1693682453450537057 (
  cons item1693920140524751339 (
  cons item1696413527299839937 (
  cons item1696709205090915887 (
  cons item1699286576721227309 (
  cons item1700422823919532871 (
  cons item1700460449531919553 (nil))))))))))))))))))))))))
end Sieve.Check15b100
