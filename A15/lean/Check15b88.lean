import Extra
namespace Sieve.Check15b88
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr6733 : Nat.Prime 6733 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr83003 : Nat.Prime 83003 := 
  lucas 2 [2, 47, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr4648169 : Nat.Prime 4648169 := 
  lucas 3 [2, 2, 2, 7, 83003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr83003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr19577 : Nat.Prime 19577 := 
  lucas 3 [2, 2, 2, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr48081113 : Nat.Prime 48081113 := 
  lucas 3 [2, 2, 2, 307, 19577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr307, pr19577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1504752372429809357 : Extra.Classified 1504752372429809357 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [6733, 4648169, 48081113] ⟨pr6733, pr4648169, pr48081113, trivial⟩ (by decide +kernel)⟩
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr46049 : Nat.Prime 46049 := 
  lucas 3 [2, 2, 2, 2, 2, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr348389 : Nat.Prime 348389 := 
  lucas 2 [2, 2, 251, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr251, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr4669232010929 : Nat.Prime 4669232010929 := 
  lucas 3 [2, 2, 2, 2, 797, 1051, 348389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr797, pr1051, pr348389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1505094254098887671 : Extra.Classified 1505094254098887671 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 46049, 4669232010929] ⟨pr7, pr46049, pr4669232010929, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr615761 : Nat.Prime 615761 := 
  lucas 3 [2, 2, 2, 2, 5, 43, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr43, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr601819 : Nat.Prime 601819 := 
  lucas 2 [2, 3, 7, 7, 23, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr23, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176934787 : Nat.Prime 176934787 := 
  lucas 2 [2, 3, 7, 7, 601819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr601819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1505791611384052679 : Extra.Classified 1505791611384052679 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 17, 271, 615761, 176934787] ⟨pr3, pr17, pr271, pr615761, pr176934787, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr44879 : Nat.Prime 44879 := 
  lucas 7 [2, 19, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24659 : Nat.Prime 24659 := 
  lucas 2 [2, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295909 : Nat.Prime 295909 := 
  lucas 2 [2, 2, 3, 24659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr24659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1506212462643506381 : Extra.Classified 1506212462643506381 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 103, 283, 1297, 44879, 295909] ⟨pr3, pr103, pr283, pr1297, pr44879, pr295909, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr41081 : Nat.Prime 41081 := 
  lucas 3 [2, 2, 2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2793509 : Nat.Prime 2793509 := 
  lucas 3 [2, 2, 17, 41081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr41081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55870181 : Nat.Prime 55870181 := 
  lucas 3 [2, 2, 5, 2793509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2793509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130177521731 : Nat.Prime 130177521731 := 
  lucas 2 [2, 5, 233, 55870181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr233, pr55870181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr1107550354887349 : Nat.Prime 1107550354887349 := 
  lucas 10 [2, 2, 3, 709, 130177521731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr709, pr130177521731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1506268482646794641 : Nat.Prime 1506268482646794641 := 
  lucas 3 [2, 2, 2, 2, 5, 17, 1107550354887349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr17, pr1107550354887349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1506268482646794673 : Extra.Classified 1506268482646794673 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1506268482646794641] ⟨pr1506268482646794641, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr8288081 : Nat.Prime 8288081 := 
  lucas 6 [2, 2, 2, 2, 5, 211, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr211, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr4423 : Nat.Prime 4423 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr14082833 : Nat.Prime 14082833 := 
  lucas 3 [2, 2, 2, 2, 199, 4423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr199, pr4423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr502594858601614739 : Nat.Prime 502594858601614739 := 
  lucas 2 [2, 2153, 8288081, 14082833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2153, pr8288081, pr14082833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1507784575804845241 : Extra.Classified 1507784575804845241 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 502594858601614739] ⟨pr3, pr502594858601614739, trivial⟩ (by decide +kernel)⟩
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr517717 : Nat.Prime 517717 := 
  lucas 2 [2, 2, 3, 3, 73, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr73, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr1311217 : Nat.Prime 1311217 := 
  lucas 5 [2, 2, 2, 2, 3, 59, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr59, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr456303517 : Nat.Prime 456303517 := 
  lucas 2 [2, 2, 3, 29, 1311217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr1311217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1508839893485572691 : Extra.Classified 1508839893485572691 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 2129, 517717, 456303517] ⟨pr3, pr2129, pr517717, pr456303517, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr104677 : Nat.Prime 104677 := 
  lucas 2 [2, 2, 3, 11, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr555834871 : Nat.Prime 555834871 := 
  lucas 3 [2, 3, 3, 5, 59, 104677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr59, pr104677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr16363 : Nat.Prime 16363 := 
  lucas 2 [2, 3, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90487391 : Nat.Prime 90487391 := 
  lucas 7 [2, 5, 7, 79, 16363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr79, pr16363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2714621731 : Nat.Prime 2714621731 := 
  lucas 3 [2, 3, 5, 90487391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr90487391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1508881419664181957 : Extra.Classified 1508881419664181957 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [555834871, 2714621731] ⟨pr555834871, pr2714621731, trivial⟩ (by decide +kernel)⟩
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr15619 : Nat.Prime 15619 := 
  lucas 7 [2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr722648661907763 : Nat.Prime 722648661907763 := 
  lucas 2 [2, 37, 47, 53, 499, 503, 15619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr47, pr53, pr499, pr503, pr15619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1509613054725325099 : Extra.Classified 1509613054725325099 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [2089, 722648661907763] ⟨pr2089, pr722648661907763, trivial⟩ (by decide +kernel)⟩
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr128951 : Nat.Prime 128951 := 
  lucas 7 [2, 5, 5, 2579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr2579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr188827 : Nat.Prime 188827 := 
  lucas 3 [2, 3, 11, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260203607 : Nat.Prime 260203607 := 
  lucas 5 [2, 13, 53, 188827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr53, pr188827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1510008850227543779 : Extra.Classified 1510008850227543779 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 2143, 128951, 260203607] ⟨pr3, pr7, pr2143, pr128951, pr260203607, trivial⟩ (by decide +kernel)⟩
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr827389 : Nat.Prime 827389 := 
  lucas 6 [2, 2, 3, 3, 3, 47, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr47, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263109703 : Nat.Prime 263109703 := 
  lucas 5 [2, 3, 53, 827389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr827389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11369 : Nat.Prime 11369 := 
  lucas 3 [2, 2, 2, 7, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1511668478510507893 : Nat.Prime 1511668478510507893 := 
  lucas 2 [2, 2, 3, 23, 1831, 11369, 263109703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr1831, pr11369, pr263109703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1511668478510507909 : Extra.Classified 1511668478510507909 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1511668478510507893] ⟨pr1511668478510507893, trivial⟩ (by decide +kernel)⟩
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr4019 : Nat.Prime 4019 := by norm_num
theorem pr96457 : Nat.Prime 96457 := 
  lucas 5 [2, 2, 2, 3, 4019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr4019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr6991203361 : Nat.Prime 6991203361 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 5, 151, 96457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr151, pr96457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr1171152404627999 : Nat.Prime 1171152404627999 := 
  lucas 19 [2, 13, 17, 379, 6991203361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr379, pr6991203361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1511957754374746837 : Extra.Classified 1511957754374746837 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1291, 1171152404627999] ⟨pr1291, pr1171152404627999, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr793981 : Nat.Prime 793981 := 
  lucas 2 [2, 2, 3, 3, 5, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36217 : Nat.Prime 36217 := 
  lucas 19 [2, 2, 2, 3, 3, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18687973 : Nat.Prime 18687973 := 
  lucas 2 [2, 2, 3, 43, 36217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr36217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8035828391 : Nat.Prime 8035828391 := 
  lucas 13 [2, 5, 43, 18687973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr18687973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1512129929626357423 : Extra.Classified 1512129929626357423 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 79, 793981, 8035828391] ⟨pr3, pr79, pr793981, pr8035828391, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr5987 : Nat.Prime 5987 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr1519644289 : Nat.Prime 1519644289 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 661, 5987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr661, pr5987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr3627205521239743 : Nat.Prime 3627205521239743 := 
  lucas 3 [2, 3, 13, 71, 431, 1519644289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr71, pr431, pr1519644289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1512544702356976927 : Extra.Classified 1512544702356976927 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 139, 3627205521239743] ⟨pr3, pr139, pr3627205521239743, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr34513 : Nat.Prime 34513 := 
  lucas 11 [2, 2, 2, 2, 3, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138053 : Nat.Prime 138053 := 
  lucas 2 [2, 2, 34513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr34513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7561 : Nat.Prime 7561 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr38651 : Nat.Prime 38651 := 
  lucas 2 [2, 5, 5, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1159531 : Nat.Prime 1159531 := 
  lucas 2 [2, 3, 5, 38651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr38651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2191803472751 : Nat.Prime 2191803472751 := 
  lucas 7 [2, 5, 5, 5, 7561, 1159531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7561, pr1159531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1512925224118469023 : Extra.Classified 1512925224118469023 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 138053, 2191803472751] ⟨pr5, pr138053, pr2191803472751, trivial⟩ (by decide +kernel)⟩
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr166909 : Nat.Prime 166909 := 
  lucas 2 [2, 2, 3, 7, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269658180401 : Nat.Prime 269658180401 := 
  lucas 6 [2, 2, 2, 2, 5, 5, 7, 577, 166909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr7, pr577, pr166909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1513056634419077833 : Extra.Classified 1513056634419077833 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 1289, 1451, 269658180401] ⟨pr3, pr1289, pr1451, pr269658180401, trivial⟩ (by decide +kernel)⟩
theorem pr10987 : Nat.Prime 10987 := 
  lucas 2 [2, 3, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3491 : Nat.Prime 3491 := by norm_num
theorem pr20947 : Nat.Prime 20947 := 
  lucas 3 [2, 3, 3491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1256821 : Nat.Prime 1256821 := 
  lucas 2 [2, 2, 3, 5, 20947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr20947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12568211 : Nat.Prime 12568211 := 
  lucas 2 [2, 5, 1256821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1256821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr45918738117583 : Nat.Prime 45918738117583 := 
  lucas 3 [2, 3, 11, 197, 281, 12568211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr197, pr281, pr12568211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1513527527093653271 : Extra.Classified 1513527527093653271 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 10987, 45918738117583] ⟨pr3, pr10987, pr45918738117583, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr10391 : Nat.Prime 10391 := 
  lucas 19 [2, 5, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6373 : Nat.Prime 6373 := by norm_num
theorem pr140207 : Nat.Prime 140207 := 
  lucas 5 [2, 11, 6373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr6373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79076749 : Nat.Prime 79076749 := 
  lucas 6 [2, 2, 3, 47, 140207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr140207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1513912181390270257 : Extra.Classified 1513912181390270257 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 11, 139, 241, 10391, 79076749] ⟨pr5, pr11, pr139, pr241, pr10391, pr79076749, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr93479 : Nat.Prime 93479 := 
  lucas 7 [2, 7, 11, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr1459901 : Nat.Prime 1459901 := 
  lucas 2 [2, 2, 5, 5, 13, 1123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr13, pr1123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406680855025421 : Nat.Prime 406680855025421 := 
  lucas 3 [2, 2, 5, 149, 93479, 1459901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr149, pr93479, pr1459901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1514072823259642391 : Extra.Classified 1514072823259642391 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 73, 406680855025421] ⟨pr3, pr17, pr73, pr406680855025421, trivial⟩ (by decide +kernel)⟩
theorem pr16381 : Nat.Prime 16381 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr458669 : Nat.Prime 458669 := 
  lucas 2 [2, 2, 7, 16381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr16381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7951 : Nat.Prime 7951 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr17497 : Nat.Prime 17497 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72104634091952591 : Nat.Prime 72104634091952591 := 
  lucas 17 [2, 5, 113, 7951, 17497, 458669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr113, pr7951, pr17497, pr458669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1514197315931006459 : Extra.Classified 1514197315931006459 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 72104634091952591] ⟨pr3, pr7, pr72104634091952591, trivial⟩ (by decide +kernel)⟩
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr10271 : Nat.Prime 10271 := 
  lucas 7 [2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20543 : Nat.Prime 20543 := 
  lucas 5 [2, 10271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr13432777 : Nat.Prime 13432777 := 
  lucas 5 [2, 2, 2, 3, 7, 37, 2161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr37, pr2161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7388027351 : Nat.Prime 7388027351 := 
  lucas 11 [2, 5, 5, 11, 13432777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr11, pr13432777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1515445875027856109 : Extra.Classified 1515445875027856109 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 1997, 20543, 7388027351] ⟨pr5, pr1997, pr20543, pr7388027351, trivial⟩ (by decide +kernel)⟩
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr79817 : Nat.Prime 79817 := 
  lucas 3 [2, 2, 2, 11, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176235937 : Nat.Prime 176235937 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 23, 79817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr23, pr79817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr138821 : Nat.Prime 138821 := 
  lucas 2 [2, 2, 5, 11, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8599405667 : Nat.Prime 8599405667 := 
  lucas 2 [2, 47, 659, 138821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr659, pr138821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1515524315366857027 : Extra.Classified 1515524315366857027 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [176235937, 8599405667] ⟨pr176235937, pr8599405667, trivial⟩ (by decide +kernel)⟩
theorem pr2243 : Nat.Prime 2243 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr15107 : Nat.Prime 15107 := 
  lucas 2 [2, 7, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr55291 : Nat.Prime 55291 := 
  lucas 11 [2, 3, 5, 19, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr809587 : Nat.Prime 809587 := 
  lucas 2 [2, 3, 3, 41, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1516790057936920841 : Extra.Classified 1516790057936920841 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [2243, 15107, 55291, 809587] ⟨pr2243, pr15107, pr55291, pr809587, trivial⟩ (by decide +kernel)⟩
theorem pr7621 : Nat.Prime 7621 := by norm_num
theorem pr370597 : Nat.Prime 370597 := 
  lucas 2 [2, 2, 3, 89, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49201 : Nat.Prime 49201 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25584521 : Nat.Prime 25584521 := 
  lucas 6 [2, 2, 2, 5, 13, 49201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr49201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1517436220061810549 : Extra.Classified 1517436220061810549 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 7621, 370597, 25584521] ⟨pr3, pr7, pr7621, pr370597, pr25584521, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1504752372429809357, 1505094254098887671, 1505791611384052679, 1506212462643506381, 1506268482646794673, 1507784575804845241, 1508839893485572691, 1508881419664181957, 1509613054725325099, 1510008850227543779, 1511668478510507909, 1511957754374746837, 1512129929626357423, 1512544702356976927, 1512925224118469023, 1513056634419077833, 1513527527093653271, 1513912181390270257, 1514072823259642391, 1514197315931006459, 1515445875027856109, 1515524315366857027, 1516790057936920841, 1517436220061810549]
theorem checked : Safe Extra.Classified entries :=
  cons item1504752372429809357 (
  cons item1505094254098887671 (
  cons item1505791611384052679 (
  cons item1506212462643506381 (
  cons item1506268482646794673 (
  cons item1507784575804845241 (
  cons item1508839893485572691 (
  cons item1508881419664181957 (
  cons item1509613054725325099 (
  cons item1510008850227543779 (
  cons item1511668478510507909 (
  cons item1511957754374746837 (
  cons item1512129929626357423 (
  cons item1512544702356976927 (
  cons item1512925224118469023 (
  cons item1513056634419077833 (
  cons item1513527527093653271 (
  cons item1513912181390270257 (
  cons item1514072823259642391 (
  cons item1514197315931006459 (
  cons item1515445875027856109 (
  cons item1515524315366857027 (
  cons item1516790057936920841 (
  cons item1517436220061810549 (nil))))))))))))))))))))))))
end Sieve.Check15b88
