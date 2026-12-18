import Extra
namespace Sieve.Check15b91
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr109849 : Nat.Prime 109849 := 
  lucas 7 [2, 2, 2, 3, 23, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr123677 : Nat.Prime 123677 := 
  lucas 2 [2, 2, 7, 7, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr473682320555419 : Nat.Prime 473682320555419 := 
  lucas 2 [2, 3, 3, 13, 149, 109849, 123677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr149, pr109849, pr123677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1548467505895672903 : Extra.Classified 1548467505895672903 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 467, 473682320555419] ⟨pr7, pr467, pr473682320555419, trivial⟩ (by decide +kernel)⟩
theorem pr6217 : Nat.Prime 6217 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr294282083 : Nat.Prime 294282083 := 
  lucas 2 [2, 29, 1193, 4253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr1193, pr4253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr5099 : Nat.Prime 5099 := by norm_num
theorem pr249090360642023 : Nat.Prime 249090360642023 := 
  lucas 5 [2, 83, 5099, 294282083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr5099, pr294282083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1548594772111457023 : Extra.Classified 1548594772111457023 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [6217, 249090360642023] ⟨pr6217, pr249090360642023, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr7944919 : Nat.Prime 7944919 := 
  lucas 3 [2, 3, 487, 2719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr487, pr2719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326726848957 : Nat.Prime 326726848957 := 
  lucas 2 [2, 2, 3, 23, 149, 7944919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr149, pr7944919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21220255386059237 : Nat.Prime 21220255386059237 := 
  lucas 2 [2, 2, 13, 1249, 326726848957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1249, pr326726848957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1549078643182326349 : Extra.Classified 1549078643182326349 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [73, 21220255386059237] ⟨pr73, pr21220255386059237, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr320214313 : Nat.Prime 320214313 := 
  lucas 5 [2, 2, 2, 3, 3, 11, 17, 17, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr17, pr17, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr7248371189069 : Nat.Prime 7248371189069 := 
  lucas 2 [2, 2, 5659, 320214313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5659, pr320214313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1550114917380729137 : Extra.Classified 1550114917380729137 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 137, 223, 7248371189069] ⟨pr7, pr137, pr223, pr7248371189069, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr195157 : Nat.Prime 195157 := 
  lucas 5 [2, 2, 3, 3, 3, 13, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59327729 : Nat.Prime 59327729 := 
  lucas 3 [2, 2, 2, 2, 19, 195157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr195157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1144550547869 : Nat.Prime 1144550547869 := 
  lucas 3 [2, 2, 7, 13, 53, 59327729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr53, pr59327729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1551340980839860699 : Extra.Classified 1551340980839860699 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 109, 829, 1144550547869] ⟨pr3, pr5, pr109, pr829, pr1144550547869, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr4003 : Nat.Prime 4003 := by norm_num
theorem pr24019 : Nat.Prime 24019 := 
  lucas 2 [2, 3, 4003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23634697 : Nat.Prime 23634697 := 
  lucas 5 [2, 2, 2, 3, 41, 24019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr24019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr57782071 : Nat.Prime 57782071 := 
  lucas 7 [2, 3, 3, 5, 197, 3259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr197, pr3259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1552757398513582783 : Extra.Classified 1552757398513582783 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 379, 23634697, 57782071] ⟨pr3, pr379, pr23634697, pr57782071, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr13921 : Nat.Prime 13921 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47275717 : Nat.Prime 47275717 := 
  lucas 2 [2, 2, 3, 283, 13921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr283, pr13921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189102869 : Nat.Prime 189102869 := 
  lucas 2 [2, 2, 47275717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47275717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4133 : Nat.Prime 4133 := by norm_num
theorem pr4689372945463 : Nat.Prime 4689372945463 := 
  lucas 5 [2, 3, 4133, 189102869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4133, pr189102869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1553725248647314423 : Extra.Classified 1553725248647314423 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 179, 617, 4689372945463] ⟨pr3, pr179, pr617, pr4689372945463, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1487819 : Nat.Prime 1487819 := 
  lucas 2 [2, 367, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr367, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2975639 : Nat.Prime 2975639 := 
  lucas 7 [2, 1487819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1487819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr3351097 : Nat.Prime 3351097 := 
  lucas 19 [2, 2, 2, 3, 3, 7, 61, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr61, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1553853072151152949 : Extra.Classified 1553853072151152949 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 113, 197, 2975639, 3351097] ⟨pr7, pr113, pr197, pr2975639, pr3351097, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr17919133 : Nat.Prime 17919133 := 
  lucas 2 [2, 2, 3, 7, 11, 11, 41, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr11, pr41, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr228233 : Nat.Prime 228233 := 
  lucas 3 [2, 2, 2, 47, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86802487493 : Nat.Prime 86802487493 := 
  lucas 2 [2, 2, 7, 17, 17, 47, 228233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr17, pr47, pr228233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1555425318117904081 : Extra.Classified 1555425318117904081 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17919133, 86802487493] ⟨pr17919133, pr86802487493, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr14669 : Nat.Prime 14669 := 
  lucas 2 [2, 2, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19841 : Nat.Prime 19841 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8941 : Nat.Prime 8941 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr254532389 : Nat.Prime 254532389 := 
  lucas 2 [2, 2, 11, 647, 8941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr647, pr8941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1555702014765271349 : Extra.Classified 1555702014765271349 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 14669, 19841, 254532389] ⟨pr3, pr7, pr14669, pr19841, pr254532389, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr5569 : Nat.Prime 5569 := by norm_num
theorem pr189347 : Nat.Prime 189347 := 
  lucas 2 [2, 17, 5569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr5569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr1746312383 : Nat.Prime 1746312383 := 
  lucas 5 [2, 19, 211, 433, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr211, pr433, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3967908129406813 : Nat.Prime 3967908129406813 := 
  lucas 2 [2, 2, 3, 189347, 1746312383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr189347, pr1746312383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1559387894856877541 : Extra.Classified 1559387894856877541 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 131, 3967908129406813] ⟨pr3, pr131, pr3967908129406813, trivial⟩ (by decide +kernel)⟩
theorem pr13441 : Nat.Prime 13441 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295703 : Nat.Prime 295703 := 
  lucas 5 [2, 11, 13441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr185441 : Nat.Prime 185441 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 19, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr19, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1758537003001 : Nat.Prime 1758537003001 := 
  lucas 37 [2, 2, 2, 3, 5, 5, 5, 29, 109, 185441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr29, pr109, pr185441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1560014002195214141 : Extra.Classified 1560014002195214141 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 295703, 1758537003001] ⟨pr3, pr295703, pr1758537003001, trivial⟩ (by decide +kernel)⟩
theorem pr8387 : Nat.Prime 8387 := by norm_num
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36433 : Nat.Prime 36433 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr768590569 : Nat.Prime 768590569 := 
  lucas 11 [2, 2, 2, 3, 3, 293, 36433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr293, pr36433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1560404816062973633 : Extra.Classified 1560404816062973633 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 8387, 11527, 768590569] ⟨pr3, pr7, pr8387, pr11527, pr768590569, trivial⟩ (by decide +kernel)⟩
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr42821 : Nat.Prime 42821 := 
  lucas 2 [2, 2, 5, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr342569 : Nat.Prime 342569 := 
  lucas 3 [2, 2, 2, 42821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr42821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2971 : Nat.Prime 2971 := by norm_num
theorem pr1154154013867 : Nat.Prime 1154154013867 := 
  lucas 2 [2, 3, 3, 3, 3, 7, 2971, 342569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr2971, pr342569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9692585408455067 : Nat.Prime 9692585408455067 := 
  lucas 2 [2, 13, 17, 19, 1154154013867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr19, pr1154154013867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1560506250761282171 : Extra.Classified 1560506250761282171 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 23, 9692585408455067] ⟨pr7, pr23, pr9692585408455067, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1917541 : Nat.Prime 1917541 := 
  lucas 6 [2, 2, 3, 3, 3, 5, 53, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr53, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr60331 : Nat.Prime 60331 := 
  lucas 12 [2, 3, 5, 2011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47200363756969 : Nat.Prime 47200363756969 := 
  lucas 7 [2, 2, 2, 3, 17, 60331, 1917541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr60331, pr1917541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1560585626896667071 : Extra.Classified 1560585626896667071 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 103, 107, 47200363756969] ⟨pr3, pr103, pr107, pr47200363756969, trivial⟩ (by decide +kernel)⟩
theorem pr9277 : Nat.Prime 9277 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr26407 : Nat.Prime 26407 := 
  lucas 5 [2, 3, 3, 3, 3, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739397 : Nat.Prime 739397 := 
  lucas 2 [2, 2, 7, 26407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr26407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547153781 : Nat.Prime 547153781 := 
  lucas 2 [2, 2, 5, 37, 739397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr739397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561152760890581387 : Extra.Classified 1561152760890581387 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 53, 829, 9277, 547153781] ⟨pr7, pr53, pr829, pr9277, pr547153781, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr11508816113 : Nat.Prime 11508816113 := 
  lucas 3 [2, 2, 2, 2, 29, 41, 701, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr41, pr701, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561285360904693789 : Extra.Classified 1561285360904693789 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 37, 167, 4391, 11508816113] ⟨pr5, pr37, pr167, pr4391, pr11508816113, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr11483 : Nat.Prime 11483 := 
  lucas 2 [2, 5741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68899 : Nat.Prime 68899 := 
  lucas 2 [2, 3, 11483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283450487 : Nat.Prime 283450487 := 
  lucas 10 [2, 11, 11, 17, 68899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr17, pr68899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1040187889460459 : Nat.Prime 1040187889460459 := 
  lucas 2 [2, 37, 101, 491, 283450487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr101, pr491, pr283450487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561322022080149471 : Extra.Classified 1561322022080149471 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [19, 79, 1040187889460459] ⟨pr19, pr79, pr1040187889460459, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr21193 : Nat.Prime 21193 := 
  lucas 11 [2, 2, 2, 3, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126151 : Nat.Prime 126151 := 
  lucas 11 [2, 3, 5, 5, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42386737 : Nat.Prime 42386737 := 
  lucas 15 [2, 2, 2, 2, 3, 7, 126151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr126151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14241943633 : Nat.Prime 14241943633 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 42386737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr42386737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561364062545496241 : Extra.Classified 1561364062545496241 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 739, 21193, 14241943633] ⟨pr7, pr739, pr21193, pr14241943633, trivial⟩ (by decide +kernel)⟩
theorem pr17539 : Nat.Prime 17539 := 
  lucas 3 [2, 3, 37, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1894213 : Nat.Prime 1894213 := 
  lucas 5 [2, 2, 3, 3, 3, 17539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr17539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136383337 : Nat.Prime 136383337 := 
  lucas 7 [2, 2, 2, 3, 3, 1894213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1894213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr31091 : Nat.Prime 31091 := 
  lucas 2 [2, 5, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr336777713 : Nat.Prime 336777713 := 
  lucas 3 [2, 2, 2, 2, 677, 31091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr677, pr31091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673555427 : Nat.Prime 673555427 := 
  lucas 2 [2, 336777713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr336777713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561649525408242379 : Extra.Classified 1561649525408242379 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 136383337, 673555427] ⟨pr17, pr136383337, pr673555427, trivial⟩ (by decide +kernel)⟩
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr5657 : Nat.Prime 5657 := by norm_num
theorem pr22091 : Nat.Prime 22091 := 
  lucas 2 [2, 5, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44497 : Nat.Prime 44497 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53081094259 : Nat.Prime 53081094259 := 
  lucas 2 [2, 3, 3, 3, 22091, 44497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr22091, pr44497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1561754980910670779 : Extra.Classified 1561754980910670779 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 743, 5657, 53081094259] ⟨pr7, pr743, pr5657, pr53081094259, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr20143 : Nat.Prime 20143 := 
  lucas 5 [2, 3, 3, 3, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr483433 : Nat.Prime 483433 := 
  lucas 5 [2, 2, 2, 3, 20143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr20143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr464119 : Nat.Prime 464119 := 
  lucas 3 [2, 3, 103, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2572147499 : Nat.Prime 2572147499 := 
  lucas 2 [2, 17, 163, 464119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr163, pr464119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1563030454228272283 : Extra.Classified 1563030454228272283 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 419, 483433, 2572147499] ⟨pr3, pr419, pr483433, pr2572147499, trivial⟩ (by decide +kernel)⟩
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr100699 : Nat.Prime 100699 := 
  lucas 2 [2, 3, 13, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1006991 : Nat.Prime 1006991 := 
  lucas 13 [2, 5, 100699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr100699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68475389 : Nat.Prime 68475389 := 
  lucas 2 [2, 2, 17, 1006991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr1006991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15338487137 : Nat.Prime 15338487137 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 68475389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr68475389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1563673021474054171 : Nat.Prime 1563673021474054171 := 
  lucas 3 [2, 3, 5, 17, 47, 4253, 15338487137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr47, pr4253, pr15338487137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1563673021474054187 : Extra.Classified 1563673021474054187 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1563673021474054171] ⟨pr1563673021474054171, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr71537 : Nat.Prime 71537 := 
  lucas 3 [2, 2, 2, 2, 17, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18599621 : Nat.Prime 18599621 := 
  lucas 2 [2, 2, 5, 13, 71537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr71537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17409245257 : Nat.Prime 17409245257 := 
  lucas 7 [2, 2, 2, 3, 3, 13, 18599621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr18599621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr417821886169 : Nat.Prime 417821886169 := 
  lucas 22 [2, 2, 2, 3, 17409245257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17409245257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1671287544677 : Nat.Prime 1671287544677 := 
  lucas 2 [2, 2, 417821886169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr417821886169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr51991 : Nat.Prime 51991 := 
  lucas 7 [2, 3, 5, 1733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1564054393235434327 : Nat.Prime 1564054393235434327 := 
  lucas 5 [2, 3, 3, 51991, 1671287544677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr51991, pr1671287544677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1564054393235434391 : Extra.Classified 1564054393235434391 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1564054393235434327] ⟨pr1564054393235434327, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1548467505895672903, 1548594772111457023, 1549078643182326349, 1550114917380729137, 1551340980839860699, 1552757398513582783, 1553725248647314423, 1553853072151152949, 1555425318117904081, 1555702014765271349, 1559387894856877541, 1560014002195214141, 1560404816062973633, 1560506250761282171, 1560585626896667071, 1561152760890581387, 1561285360904693789, 1561322022080149471, 1561364062545496241, 1561649525408242379, 1561754980910670779, 1563030454228272283, 1563673021474054187, 1564054393235434391]
theorem checked : Safe Extra.Classified entries :=
  cons item1548467505895672903 (
  cons item1548594772111457023 (
  cons item1549078643182326349 (
  cons item1550114917380729137 (
  cons item1551340980839860699 (
  cons item1552757398513582783 (
  cons item1553725248647314423 (
  cons item1553853072151152949 (
  cons item1555425318117904081 (
  cons item1555702014765271349 (
  cons item1559387894856877541 (
  cons item1560014002195214141 (
  cons item1560404816062973633 (
  cons item1560506250761282171 (
  cons item1560585626896667071 (
  cons item1561152760890581387 (
  cons item1561285360904693789 (
  cons item1561322022080149471 (
  cons item1561364062545496241 (
  cons item1561649525408242379 (
  cons item1561754980910670779 (
  cons item1563030454228272283 (
  cons item1563673021474054187 (
  cons item1564054393235434391 (nil))))))))))))))))))))))))
end Sieve.Check15b91
