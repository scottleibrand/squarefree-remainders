import Extra
namespace Sieve.Check15b86
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr8419 : Nat.Prime 8419 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr42649 : Nat.Prime 42649 := 
  lucas 11 [2, 2, 2, 3, 1777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22774567 : Nat.Prime 22774567 := 
  lucas 3 [2, 3, 89, 42649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr42649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr546589609 : Nat.Prime 546589609 := 
  lucas 14 [2, 2, 2, 3, 22774567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr22774567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1472514718173456973 : Extra.Classified 1472514718173456973 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 17, 2689, 8419, 546589609] ⟨pr7, pr17, pr2689, pr8419, pr546589609, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr373320977 : Nat.Prime 373320977 := 
  lucas 5 [2, 2, 2, 2, 7, 53, 61, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr53, pr61, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1473527382976368857 : Extra.Classified 1473527382976368857 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 191, 587, 2347, 373320977] ⟨pr3, pr5, pr191, pr587, pr2347, pr373320977, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr45610759 : Nat.Prime 45610759 := 
  lucas 15 [2, 3, 3, 97, 151, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr151, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9887 : Nat.Prime 9887 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr12220333 : Nat.Prime 12220333 := 
  lucas 2 [2, 2, 3, 103, 9887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr103, pr9887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1539761959 : Nat.Prime 1539761959 := 
  lucas 3 [2, 3, 3, 7, 12220333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr12220333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1474823944215654509 : Extra.Classified 1474823944215654509 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 45610759, 1539761959] ⟨pr3, pr7, pr45610759, pr1539761959, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr6847597 : Nat.Prime 6847597 := 
  lucas 2 [2, 2, 3, 3, 7, 29, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr29, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr353059663575469 : Nat.Prime 353059663575469 := 
  lucas 2 [2, 2, 3, 881, 4877, 6847597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr881, pr4877, pr6847597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1475436334081884959 : Extra.Classified 1475436334081884959 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 199, 353059663575469] ⟨pr3, pr7, pr199, pr353059663575469, trivial⟩ (by decide +kernel)⟩
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr17191 : Nat.Prime 17191 := 
  lucas 3 [2, 3, 3, 5, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr34939 : Nat.Prime 34939 := 
  lucas 2 [2, 3, 3, 3, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122870976642233 : Nat.Prime 122870976642233 := 
  lucas 3 [2, 2, 2, 7, 13, 281, 17191, 34939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr281, pr17191, pr34939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr245741953284467 : Nat.Prime 245741953284467 := 
  lucas 2 [2, 122870976642233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr122870976642233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1475680429473224591 : Extra.Classified 1475680429473224591 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 1201, 245741953284467] ⟨pr5, pr1201, pr245741953284467, trivial⟩ (by decide +kernel)⟩
theorem pr5351 : Nat.Prime 5351 := by norm_num
theorem pr6827 : Nat.Prime 6827 := by norm_num
theorem pr955781 : Nat.Prime 955781 := 
  lucas 2 [2, 2, 5, 7, 6827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr6827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr44533 : Nat.Prime 44533 := 
  lucas 2 [2, 2, 3, 3, 1237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3206377 : Nat.Prime 3206377 := 
  lucas 7 [2, 2, 2, 3, 3, 44533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr44533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91937826463111 : Nat.Prime 91937826463111 := 
  lucas 3 [2, 3, 5, 955781, 3206377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr955781, pr3206377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1475877928212322931 : Extra.Classified 1475877928212322931 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5351, 91937826463111] ⟨pr3, pr5351, pr91937826463111, trivial⟩ (by decide +kernel)⟩
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr614729 : Nat.Prime 614729 := 
  lucas 3 [2, 2, 2, 43, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr141387671 : Nat.Prime 141387671 := 
  lucas 17 [2, 5, 23, 614729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr614729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1477414140524866273 : Extra.Classified 1477414140524866273 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 389, 997, 1283, 141387671] ⟨pr3, pr7, pr389, pr997, pr1283, pr141387671, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr58321 : Nat.Prime 58321 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349927 : Nat.Prime 349927 := 
  lucas 3 [2, 3, 58321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr58321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4509159323 : Nat.Prime 4509159323 := 
  lucas 2 [2, 17, 379, 349927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr379, pr349927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2479234997290507 : Nat.Prime 2479234997290507 := 
  lucas 3 [2, 3, 7, 13, 19, 53, 4509159323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr19, pr53, pr4509159323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9916939989162029 : Nat.Prime 9916939989162029 := 
  lucas 2 [2, 2, 2479234997290507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2479234997290507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1477624058385146417 : Extra.Classified 1477624058385146417 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [149, 9916939989162029] ⟨pr149, pr9916939989162029, trivial⟩ (by decide +kernel)⟩
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr13177 : Nat.Prime 13177 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52709 : Nat.Prime 52709 := 
  lucas 2 [2, 2, 13177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8081 : Nat.Prime 8081 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr212853541 : Nat.Prime 212853541 := 
  lucas 6 [2, 2, 3, 5, 439, 8081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr439, pr8081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1277121247 : Nat.Prime 1277121247 := 
  lucas 6 [2, 3, 212853541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr212853541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1477783401939724223 : Extra.Classified 1477783401939724223 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [29, 757, 52709, 1277121247] ⟨pr29, pr757, pr52709, pr1277121247, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr12487 : Nat.Prime 12487 := 
  lucas 3 [2, 3, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51871 : Nat.Prime 51871 := 
  lucas 7 [2, 3, 5, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr80789 : Nat.Prime 80789 := 
  lucas 2 [2, 2, 19, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1478216492850598789 : Extra.Classified 1478216492850598789 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 41, 53, 12487, 51871, 80789] ⟨pr13, pr41, pr53, pr12487, pr51871, pr80789, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr80989 : Nat.Prime 80989 := 
  lucas 2 [2, 2, 3, 17, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr123427237 : Nat.Prime 123427237 := 
  lucas 5 [2, 2, 3, 127, 80989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr127, pr80989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr493708949 : Nat.Prime 493708949 := 
  lucas 2 [2, 2, 123427237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr123427237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1478699096438037973 : Nat.Prime 1478699096438037973 := 
  lucas 2 [2, 2, 3, 113, 331, 6673, 493708949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr331, pr6673, pr493708949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1478699096438037989 : Extra.Classified 1478699096438037989 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1478699096438037973] ⟨pr1478699096438037973, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr111827 : Nat.Prime 111827 := 
  lucas 2 [2, 11, 13, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr269308938329 : Nat.Prime 269308938329 := 
  lucas 3 [2, 2, 2, 461, 653, 111827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr461, pr653, pr111827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1479061655765982983 : Extra.Classified 1479061655765982983 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [71, 103, 751, 269308938329] ⟨pr71, pr103, pr751, pr269308938329, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr230233 : Nat.Prime 230233 := 
  lucas 7 [2, 2, 2, 3, 53, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr140603 : Nat.Prime 140603 := 
  lucas 2 [2, 7, 11, 11, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr11, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1324761467 : Nat.Prime 1324761467 := 
  lucas 2 [2, 7, 673, 140603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr673, pr140603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1479268463134283351 : Nat.Prime 1479268463134283351 := 
  lucas 19 [2, 5, 5, 97, 230233, 1324761467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr97, pr230233, pr1324761467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1479268463134283383 : Extra.Classified 1479268463134283383 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1479268463134283351] ⟨pr1479268463134283351, trivial⟩ (by decide +kernel)⟩
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr318881 : Nat.Prime 318881 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6563 : Nat.Prime 6563 := by norm_num
theorem pr481565333554313 : Nat.Prime 481565333554313 := 
  lucas 3 [2, 2, 2, 7, 7, 587, 6563, 318881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr587, pr6563, pr318881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1479850270012403977 : Extra.Classified 1479850270012403977 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 439, 481565333554313] ⟨pr7, pr439, pr481565333554313, trivial⟩ (by decide +kernel)⟩
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr26759 : Nat.Prime 26759 := 
  lucas 13 [2, 17, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr1480755033422984617 : Nat.Prime 1480755033422984617 := 
  lucas 15 [2, 2, 2, 3, 11, 199, 401, 1013, 2593, 26759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr199, pr401, pr1013, pr2593, pr26759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1480755033422984873 : Extra.Classified 1480755033422984873 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1480755033422984617] ⟨pr1480755033422984617, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5737 : Nat.Prime 5737 := by norm_num
theorem pr9479 : Nat.Prime 9479 := by norm_num
theorem pr113749 : Nat.Prime 113749 := 
  lucas 2 [2, 2, 3, 9479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr998943719 : Nat.Prime 998943719 := 
  lucas 7 [2, 4391, 113749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4391, pr113749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1481144280134784689 : Extra.Classified 1481144280134784689 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 31, 397, 5737, 998943719] ⟨pr3, pr7, pr31, pr397, pr5737, pr998943719, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2937667 : Nat.Prime 2937667 := 
  lucas 2 [2, 3, 19, 73, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr73, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70504009 : Nat.Prime 70504009 := 
  lucas 29 [2, 2, 2, 3, 2937667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2937667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4493 : Nat.Prime 4493 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr612641907053159 : Nat.Prime 612641907053159 := 
  lucas 7 [2, 967, 4493, 70504009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr967, pr4493, pr70504009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1481368131254538463 : Nat.Prime 1481368131254538463 := 
  lucas 3 [2, 3, 13, 31, 612641907053159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr31, pr612641907053159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1481368131254539487 : Extra.Classified 1481368131254539487 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1481368131254538463] ⟨pr1481368131254538463, trivial⟩ (by decide +kernel)⟩
theorem pr2971 : Nat.Prime 2971 := by norm_num
theorem pr154493 : Nat.Prime 154493 := 
  lucas 2 [2, 2, 13, 2971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr2971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr395851 : Nat.Prime 395851 := 
  lucas 3 [2, 3, 5, 5, 7, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr140893 : Nat.Prime 140893 := 
  lucas 2 [2, 2, 3, 59, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24233597 : Nat.Prime 24233597 := 
  lucas 2 [2, 2, 43, 140893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr140893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1482034911879019187 : Extra.Classified 1482034911879019187 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [154493, 395851, 24233597] ⟨pr154493, pr395851, pr24233597, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr46727 : Nat.Prime 46727 := 
  lucas 5 [2, 61, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr22131210065110231 : Nat.Prime 22131210065110231 := 
  lucas 3 [2, 3, 5, 7, 23, 23, 31, 83, 1657, 46727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr23, pr23, pr31, pr83, pr1657, pr46727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1482791074362385733 : Extra.Classified 1482791074362385733 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [67, 22131210065110231] ⟨pr67, pr22131210065110231, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr325681 : Nat.Prime 325681 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 23, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr23, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23753869417 : Nat.Prime 23753869417 := 
  lucas 5 [2, 2, 2, 3, 3, 1013, 325681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1013, pr325681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1484619760288442387 : Extra.Classified 1484619760288442387 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 31, 293, 983, 23753869417] ⟨pr7, pr31, pr293, pr983, pr23753869417, trivial⟩ (by decide +kernel)⟩
theorem pr2939 : Nat.Prime 2939 := by norm_num
theorem pr7523 : Nat.Prime 7523 := by norm_num
theorem pr1173589 : Nat.Prime 1173589 := 
  lucas 2 [2, 2, 3, 13, 7523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr7523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1401265267 : Nat.Prime 1401265267 := 
  lucas 2 [2, 3, 199, 1173589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr199, pr1173589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr505430776745833 : Nat.Prime 505430776745833 := 
  lucas 5 [2, 2, 2, 3, 7, 19, 113, 1401265267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr19, pr113, pr1401265267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1485461052856003189 : Extra.Classified 1485461052856003189 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [2939, 505430776745833] ⟨pr2939, pr505430776745833, trivial⟩ (by decide +kernel)⟩
theorem pr303029 : Nat.Prime 303029 := 
  lucas 2 [2, 2, 11, 71, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr71, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr606059 : Nat.Prime 606059 := 
  lucas 2 [2, 303029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr303029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1212119 : Nat.Prime 1212119 := 
  lucas 31 [2, 606059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr606059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126060377 : Nat.Prime 126060377 := 
  lucas 3 [2, 2, 2, 13, 1212119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr1212119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr566767454993 : Nat.Prime 566767454993 := 
  lucas 3 [2, 2, 2, 2, 281, 126060377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr281, pr126060377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr42442947634605799 : Nat.Prime 42442947634605799 := 
  lucas 6 [2, 3, 7, 1783, 566767454993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1783, pr566767454993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1485503167211202973 : Extra.Classified 1485503167211202973 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 42442947634605799] ⟨pr5, pr7, pr42442947634605799, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41959 : Nat.Prime 41959 := 
  lucas 6 [2, 3, 3, 3, 3, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1162099 : Nat.Prime 1162099 := 
  lucas 7 [2, 3, 3, 7, 23, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr23, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56289751363 : Nat.Prime 56289751363 := 
  lucas 2 [2, 3, 3, 3, 3, 13, 23, 1162099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr13, pr23, pr1162099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337738508179 : Nat.Prime 337738508179 := 
  lucas 2 [2, 3, 56289751363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr56289751363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1487972856791679421 : Extra.Classified 1487972856791679421 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 7, 41959, 337738508179] ⟨pr3, pr5, pr7, pr41959, pr337738508179, trivial⟩ (by decide +kernel)⟩
theorem pr5693 : Nat.Prime 5693 := by norm_num
theorem pr14407 : Nat.Prime 14407 := 
  lucas 19 [2, 3, 7, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr38851 : Nat.Prime 38851 := 
  lucas 3 [2, 3, 5, 5, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr621617 : Nat.Prime 621617 := 
  lucas 3 [2, 2, 2, 2, 38851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr38851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52283003662723 : Nat.Prime 52283003662723 := 
  lucas 2 [2, 3, 7, 139, 14407, 621617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr139, pr14407, pr621617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1488235699259414291 : Extra.Classified 1488235699259414291 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 5693, 52283003662723] ⟨pr5, pr5693, pr52283003662723, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1472514718173456973, 1473527382976368857, 1474823944215654509, 1475436334081884959, 1475680429473224591, 1475877928212322931, 1477414140524866273, 1477624058385146417, 1477783401939724223, 1478216492850598789, 1478699096438037989, 1479061655765982983, 1479268463134283383, 1479850270012403977, 1480755033422984873, 1481144280134784689, 1481368131254539487, 1482034911879019187, 1482791074362385733, 1484619760288442387, 1485461052856003189, 1485503167211202973, 1487972856791679421, 1488235699259414291]
theorem checked : Safe Extra.Classified entries :=
  cons item1472514718173456973 (
  cons item1473527382976368857 (
  cons item1474823944215654509 (
  cons item1475436334081884959 (
  cons item1475680429473224591 (
  cons item1475877928212322931 (
  cons item1477414140524866273 (
  cons item1477624058385146417 (
  cons item1477783401939724223 (
  cons item1478216492850598789 (
  cons item1478699096438037989 (
  cons item1479061655765982983 (
  cons item1479268463134283383 (
  cons item1479850270012403977 (
  cons item1480755033422984873 (
  cons item1481144280134784689 (
  cons item1481368131254539487 (
  cons item1482034911879019187 (
  cons item1482791074362385733 (
  cons item1484619760288442387 (
  cons item1485461052856003189 (
  cons item1485503167211202973 (
  cons item1487972856791679421 (
  cons item1488235699259414291 (nil))))))))))))))))))))))))
end Sieve.Check15b86
