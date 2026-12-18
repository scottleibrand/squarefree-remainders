import Extra
namespace Sieve.Check15b51
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr3463 : Nat.Prime 3463 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr387857 : Nat.Prime 387857 := 
  lucas 3 [2, 2, 2, 2, 7, 3463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr3463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr13577 : Nat.Prime 13577 := 
  lucas 3 [2, 2, 2, 1697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5442313297 : Nat.Prime 5442313297 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 1193, 13577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr1193, pr13577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item977318599805187439 : Extra.Classified 977318599805187439 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [463, 387857, 5442313297] ⟨pr463, pr387857, pr5442313297, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr7369 : Nat.Prime 7369 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr4804589 : Nat.Prime 4804589 := 
  lucas 2 [2, 2, 163, 7369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr163, pr7369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr129763 : Nat.Prime 129763 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 3, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279982233 : Nat.Prime 1279982233 := 
  lucas 7 [2, 2, 2, 3, 3, 137, 129763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr137, pr129763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item977816380541891195 : Extra.Classified 977816380541891195 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 53, 4804589, 1279982233] ⟨pr3, pr53, pr4804589, pr1279982233, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr17107 : Nat.Prime 17107 := 
  lucas 3 [2, 3, 2851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2976619 : Nat.Prime 2976619 := 
  lucas 2 [2, 3, 29, 17107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr17107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr15645882919 : Nat.Prime 15645882919 := 
  lucas 3 [2, 3, 17, 19, 1721, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr1721, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item978008479737892177 : Extra.Classified 978008479737892177 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 2976619, 15645882919] ⟨pr3, pr7, pr2976619, pr15645882919, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr12097 : Nat.Prime 12097 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr123049 : Nat.Prime 123049 := 
  lucas 7 [2, 2, 2, 3, 3, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97454809 : Nat.Prime 97454809 := 
  lucas 43 [2, 2, 2, 3, 3, 11, 123049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr123049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item978582044802776537 : Extra.Classified 978582044802776537 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 271, 1021, 12097, 97454809] ⟨pr3, pr271, pr1021, pr12097, pr97454809, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr52757 : Nat.Prime 52757 := 
  lucas 2 [2, 2, 11, 11, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6752897 : Nat.Prime 6752897 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 52757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr52757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1808088171751 : Nat.Prime 1808088171751 := 
  lucas 6 [2, 3, 3, 5, 5, 5, 7, 17, 6752897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr7, pr17, pr6752897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12714476023753033 : Nat.Prime 12714476023753033 := 
  lucas 5 [2, 2, 2, 3, 293, 1808088171751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr293, pr1808088171751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item979014653828991733 : Extra.Classified 979014653828991733 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11, 12714476023753033] ⟨pr7, pr11, pr12714476023753033, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2887 : Nat.Prime 2887 := by norm_num
theorem pr2927 : Nat.Prime 2927 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr99679 : Nat.Prime 99679 := 
  lucas 6 [2, 3, 37, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143936477 : Nat.Prime 143936477 := 
  lucas 2 [2, 2, 19, 19, 99679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr19, pr99679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item979120752020398649 : Extra.Classified 979120752020398649 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 23, 2887, 2927, 143936477] ⟨pr5, pr7, pr23, pr2887, pr2927, pr143936477, trivial⟩ (by decide +kernel)⟩
theorem pr7603 : Nat.Prime 7603 := by norm_num
theorem pr182473 : Nat.Prime 182473 := 
  lucas 5 [2, 2, 2, 3, 7603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr71861 : Nat.Prime 71861 := 
  lucas 7 [2, 2, 5, 3593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16617999973 : Nat.Prime 16617999973 := 
  lucas 2 [2, 2, 3, 7, 2753, 71861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr2753, pr71861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item979444627830652999 : Extra.Classified 979444627830652999 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 19, 182473, 16617999973] ⟨pr17, pr19, pr182473, pr16617999973, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr13417 : Nat.Prime 13417 := 
  lucas 5 [2, 2, 2, 3, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4629401681 : Nat.Prime 4629401681 := 
  lucas 6 [2, 2, 2, 2, 5, 19, 227, 13417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr19, pr227, pr13417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item979569086120530229 : Extra.Classified 979569086120530229 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 211, 223, 1499, 4629401681] ⟨pr3, pr211, pr223, pr1499, pr4629401681, trivial⟩ (by decide +kernel)⟩
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr405611 : Nat.Prime 405611 := 
  lucas 2 [2, 5, 47, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3244889 : Nat.Prime 3244889 := 
  lucas 3 [2, 2, 2, 405611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr405611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6997 : Nat.Prime 6997 := by norm_num
theorem pr41983 : Nat.Prime 41983 := 
  lucas 6 [2, 3, 6997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr208432167577111 : Nat.Prime 208432167577111 := 
  lucas 3 [2, 3, 3, 5, 17, 41983, 3244889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr41983, pr3244889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item979839619780002907 : Extra.Classified 979839619780002907 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 1567, 208432167577111] ⟨pr3, pr1567, pr208432167577111, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr29221 : Nat.Prime 29221 := 
  lucas 2 [2, 2, 3, 5, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19993 : Nat.Prime 19993 := 
  lucas 10 [2, 2, 2, 3, 7, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79973 : Nat.Prime 79973 := 
  lucas 2 [2, 2, 19993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr416167 : Nat.Prime 416167 := 
  lucas 5 [2, 3, 139, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34958029 : Nat.Prime 34958029 := 
  lucas 2 [2, 2, 3, 7, 416167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr416167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139832117 : Nat.Prime 139832117 := 
  lucas 2 [2, 2, 34958029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr34958029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item980317261028120591 : Extra.Classified 980317261028120591 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 29221, 79973, 139832117] ⟨pr3, pr29221, pr79973, pr139832117, trivial⟩ (by decide +kernel)⟩
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr5527 : Nat.Prime 5527 := by norm_num
theorem pr21523 : Nat.Prime 21523 := 
  lucas 2 [2, 3, 17, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr13879 : Nat.Prime 13879 := 
  lucas 6 [2, 3, 3, 3, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr305339 : Nat.Prime 305339 := 
  lucas 2 [2, 11, 13879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item980523216034822453 : Extra.Classified 980523216034822453 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 5399, 5527, 21523, 305339] ⟨pr5, pr5399, pr5527, pr21523, pr305339, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr278123 : Nat.Prime 278123 := 
  lucas 2 [2, 13, 19, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr411361 : Nat.Prime 411361 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 5, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr476419 : Nat.Prime 476419 := 
  lucas 3 [2, 3, 271, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr271, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8575543 : Nat.Prime 8575543 := 
  lucas 5 [2, 3, 3, 476419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr476419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item981118916643510877 : Extra.Classified 981118916643510877 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [278123, 411361, 8575543] ⟨pr278123, pr411361, pr8575543, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr11699 : Nat.Prime 11699 := 
  lucas 2 [2, 5849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr249947 : Nat.Prime 249947 := 
  lucas 2 [2, 47, 2659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr2659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8179 : Nat.Prime 8179 := by norm_num
theorem pr425309 : Nat.Prime 425309 := 
  lucas 2 [2, 2, 13, 8179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr8179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item981246782296400449 : Extra.Classified 981246782296400449 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 263, 11699, 249947, 425309] ⟨pr3, pr263, pr11699, pr249947, pr425309, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr17569 : Nat.Prime 17569 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2459 : Nat.Prime 2459 := by norm_num
theorem pr936805231 : Nat.Prime 936805231 := 
  lucas 3 [2, 3, 3, 3, 5, 17, 83, 2459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr17, pr83, pr2459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item981549346815791707 : Extra.Classified 981549346815791707 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 103, 193, 17569, 936805231] ⟨pr3, pr103, pr193, pr17569, pr936805231, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr245671 : Nat.Prime 245671 := 
  lucas 3 [2, 3, 5, 19, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247636369 : Nat.Prime 247636369 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 7, 245671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr245671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr6613603 : Nat.Prime 6613603 := 
  lucas 2 [2, 3, 31, 31, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr31, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr793632361 : Nat.Prime 793632361 := 
  lucas 39 [2, 2, 2, 3, 5, 6613603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr6613603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item982661180994686173 : Extra.Classified 982661180994686173 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 247636369, 793632361] ⟨pr5, pr247636369, pr793632361, trivial⟩ (by decide +kernel)⟩
theorem pr5927 : Nat.Prime 5927 := by norm_num
theorem pr47417 : Nat.Prime 47417 := 
  lucas 3 [2, 2, 2, 5927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4077863 : Nat.Prime 4077863 := 
  lucas 5 [2, 43, 47417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr47417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr10061 : Nat.Prime 10061 := 
  lucas 3 [2, 2, 5, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr190093 : Nat.Prime 190093 := 
  lucas 2 [2, 2, 3, 7, 31, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11475154039 : Nat.Prime 11475154039 := 
  lucas 3 [2, 3, 10061, 190093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10061, pr190093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item982676227573712821 : Extra.Classified 982676227573712821 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 4077863, 11475154039] ⟨pr3, pr7, pr4077863, pr11475154039, trivial⟩ (by decide +kernel)⟩
theorem pr9901 : Nat.Prime 9901 := by norm_num
theorem pr3761 : Nat.Prime 3761 := by norm_num
theorem pr22567 : Nat.Prime 22567 := 
  lucas 3 [2, 3, 3761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr28392901 : Nat.Prime 28392901 := 
  lucas 2 [2, 2, 3, 5, 5, 31, 43, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr31, pr43, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item983318829994925887 : Extra.Classified 983318829994925887 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 31, 9901, 22567, 28392901] ⟨pr5, pr31, pr9901, pr22567, pr28392901, trivial⟩ (by decide +kernel)⟩
theorem pr3313 : Nat.Prime 3313 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr476183 : Nat.Prime 476183 := 
  lucas 5 [2, 7, 7, 43, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr43, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6299 : Nat.Prime 6299 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr17813573 : Nat.Prime 17813573 := 
  lucas 2 [2, 2, 7, 101, 6299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr101, pr6299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item983590679867218537 : Extra.Classified 983590679867218537 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 3313, 476183, 17813573] ⟨pr5, pr7, pr3313, pr476183, pr17813573, trivial⟩ (by decide +kernel)⟩
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr12911 : Nat.Prime 12911 := 
  lucas 23 [2, 5, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7039 : Nat.Prime 7039 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr79357687 : Nat.Prime 79357687 := 
  lucas 3 [2, 3, 1879, 7039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1879, pr7039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5555038091 : Nat.Prime 5555038091 := 
  lucas 2 [2, 5, 7, 79357687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr79357687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item983654842514645407 : Extra.Classified 983654842514645407 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 13, 211, 12911, 5555038091] ⟨pr5, pr13, pr211, pr12911, pr5555038091, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr122953 : Nat.Prime 122953 := 
  lucas 5 [2, 2, 2, 3, 47, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2950873 : Nat.Prime 2950873 := 
  lucas 5 [2, 2, 2, 3, 122953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr122953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1575766183 : Nat.Prime 1575766183 := 
  lucas 3 [2, 3, 89, 2950873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr2950873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3239775272249 : Nat.Prime 3239775272249 := 
  lucas 3 [2, 2, 2, 257, 1575766183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr257, pr1575766183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item984279365237241067 : Extra.Classified 984279365237241067 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [149, 2039, 3239775272249] ⟨pr149, pr2039, pr3239775272249, trivial⟩ (by decide +kernel)⟩
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr18899 : Nat.Prime 18899 := 
  lucas 2 [2, 11, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr4804997 : Nat.Prime 4804997 := 
  lucas 3 [2, 2, 7, 71, 2417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr71, pr2417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2293 : Nat.Prime 2293 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr903443 : Nat.Prime 903443 := 
  lucas 2 [2, 197, 2293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr2293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1806887 : Nat.Prime 1806887 := 
  lucas 5 [2, 903443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr903443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10841323 : Nat.Prime 10841323 := 
  lucas 2 [2, 3, 1806887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1806887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item984496620355994873 : Extra.Classified 984496620355994873 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [18899, 4804997, 10841323] ⟨pr18899, pr4804997, pr10841323, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr9768529 : Nat.Prime 9768529 := 
  lucas 19 [2, 2, 2, 2, 3, 3, 7, 11, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr11, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8783 : Nat.Prime 8783 := by norm_num
theorem pr105397 : Nat.Prime 105397 := 
  lucas 2 [2, 2, 3, 8783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr985225795569266039 : Nat.Prime 985225795569266039 := 
  lucas 17 [2, 557, 859, 105397, 9768529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr557, pr859, pr105397, pr9768529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item985225795569266071 : Extra.Classified 985225795569266071 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [985225795569266039] ⟨pr985225795569266039, trivial⟩ (by decide +kernel)⟩
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr104348213 : Nat.Prime 104348213 := 
  lucas 3 [2, 2, 67, 353, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr353, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65113284913 : Nat.Prime 65113284913 := 
  lucas 5 [2, 2, 2, 2, 3, 13, 104348213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr104348213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46916205404933717 : Nat.Prime 46916205404933717 := 
  lucas 2 [2, 2, 61, 2953, 65113284913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr2953, pr65113284913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item985240313503608089 : Extra.Classified 985240313503608089 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 46916205404933717] ⟨pr3, pr7, pr46916205404933717, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr33013 : Nat.Prime 33013 := 
  lucas 5 [2, 2, 3, 3, 7, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28919389 : Nat.Prime 28919389 := 
  lucas 2 [2, 2, 3, 73, 33013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr73, pr33013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr152501 : Nat.Prime 152501 := 
  lucas 2 [2, 2, 5, 5, 5, 5, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr4867221917 : Nat.Prime 4867221917 := 
  lucas 2 [2, 2, 79, 101, 152501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr101, pr152501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item985299587769349183 : Extra.Classified 985299587769349183 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 28919389, 4867221917] ⟨pr7, pr28919389, pr4867221917, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [977318599805187439, 977816380541891195, 978008479737892177, 978582044802776537, 979014653828991733, 979120752020398649, 979444627830652999, 979569086120530229, 979839619780002907, 980317261028120591, 980523216034822453, 981118916643510877, 981246782296400449, 981549346815791707, 982661180994686173, 982676227573712821, 983318829994925887, 983590679867218537, 983654842514645407, 984279365237241067, 984496620355994873, 985225795569266071, 985240313503608089, 985299587769349183]
theorem checked : Safe Extra.Classified entries :=
  cons item977318599805187439 (
  cons item977816380541891195 (
  cons item978008479737892177 (
  cons item978582044802776537 (
  cons item979014653828991733 (
  cons item979120752020398649 (
  cons item979444627830652999 (
  cons item979569086120530229 (
  cons item979839619780002907 (
  cons item980317261028120591 (
  cons item980523216034822453 (
  cons item981118916643510877 (
  cons item981246782296400449 (
  cons item981549346815791707 (
  cons item982661180994686173 (
  cons item982676227573712821 (
  cons item983318829994925887 (
  cons item983590679867218537 (
  cons item983654842514645407 (
  cons item984279365237241067 (
  cons item984496620355994873 (
  cons item985225795569266071 (
  cons item985240313503608089 (
  cons item985299587769349183 (nil))))))))))))))))))))))))
end Sieve.Check15b51
