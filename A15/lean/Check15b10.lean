import Extra
namespace Sieve.Check15b10
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr102359 : Nat.Prime 102359 := 
  lucas 11 [2, 61, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr82013 : Nat.Prime 82013 := 
  lucas 11 [2, 2, 7, 29, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr29, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3408276078803 : Nat.Prime 3408276078803 := 
  lucas 2 [2, 7, 29, 82013, 102359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr82013, pr102359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item353482536960895603 : Extra.Classified 353482536960895603 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 181, 191, 3408276078803] ⟨pr3, pr181, pr191, pr3408276078803, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr9803 : Nat.Prime 9803 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr210241 : Nat.Prime 210241 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 3, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr187111 : Nat.Prime 187111 := 
  lucas 7 [2, 3, 3, 3, 3, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr708091267519 : Nat.Prime 708091267519 := 
  lucas 3 [2, 3, 3, 187111, 210241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr187111, pr210241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item354012353469930703 : Extra.Classified 354012353469930703 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 9803, 708091267519] ⟨pr3, pr17, pr9803, pr708091267519, trivial⟩ (by decide +kernel)⟩
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr4729 : Nat.Prime 4729 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr10271 : Nat.Prime 10271 := 
  lucas 7 [2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20543 : Nat.Prime 20543 := 
  lucas 5 [2, 10271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28172875631 : Nat.Prime 28172875631 := 
  lucas 34 [2, 5, 29, 4729, 20543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr4729, pr20543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109085374443233 : Nat.Prime 109085374443233 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 11, 28172875631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr11, pr28172875631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item355291064561610137 : Extra.Classified 355291064561610137 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3257, 109085374443233] ⟨pr3257, pr109085374443233, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr7411 : Nat.Prime 7411 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr4654109 : Nat.Prime 4654109 := 
  lucas 2 [2, 2, 157, 7411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr157, pr7411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr29179 : Nat.Prime 29179 := 
  lucas 13 [2, 3, 3, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141284719 : Nat.Prime 141284719 := 
  lucas 6 [2, 3, 3, 269, 29179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr269, pr29179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item355736974902860839 : Extra.Classified 355736974902860839 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [541, 4654109, 141284719] ⟨pr541, pr4654109, pr141284719, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr2243 : Nat.Prime 2243 := by norm_num
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr80149 : Nat.Prime 80149 := 
  lucas 6 [2, 2, 3, 6679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr961789 : Nat.Prime 961789 := 
  lucas 2 [2, 2, 3, 80149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr80149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item356161558522986407 : Extra.Classified 356161558522986407 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 53, 103, 593, 2243, 961789] ⟨pr3, pr17, pr53, pr103, pr593, pr2243, pr961789, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr15901 : Nat.Prime 15901 := 
  lucas 10 [2, 2, 3, 5, 5, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3052993 : Nat.Prime 3052993 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 15901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr15901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr71503 : Nat.Prime 71503 := 
  lucas 3 [2, 3, 17, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1045211582797453 : Nat.Prime 1045211582797453 := 
  lucas 5 [2, 2, 3, 3, 7, 19, 71503, 3052993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr19, pr71503, pr3052993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item356417149733933521 : Extra.Classified 356417149733933521 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 31, 1045211582797453] ⟨pr11, pr31, pr1045211582797453, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr1176869 : Nat.Prime 1176869 := 
  lucas 2 [2, 2, 7, 11, 3821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr3821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6521 : Nat.Prime 6521 := by norm_num
theorem pr13043 : Nat.Prime 13043 := 
  lucas 2 [2, 6521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1350791408297 : Nat.Prime 1350791408297 := 
  lucas 5 [2, 2, 2, 11, 13043, 1176869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13043, pr1176869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8104748449783 : Nat.Prime 8104748449783 := 
  lucas 5 [2, 3, 1350791408297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1350791408297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item356438732073014749 : Extra.Classified 356438732073014749 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 17, 199, 8104748449783] ⟨pr13, pr17, pr199, pr8104748449783, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr31115969 : Nat.Prime 31115969 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 149, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr149, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr2473 : Nat.Prime 2473 := by norm_num
theorem pr356113 : Nat.Prime 356113 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 2473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr2473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7834487 : Nat.Prime 7834487 := 
  lucas 5 [2, 11, 356113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr356113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11485357943 : Nat.Prime 11485357943 := 
  lucas 5 [2, 733, 7834487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr733, pr7834487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item357378041708292791 : Extra.Classified 357378041708292791 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31115969, 11485357943] ⟨pr31115969, pr11485357943, trivial⟩ (by decide +kernel)⟩
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr3673 : Nat.Prime 3673 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr7019 : Nat.Prime 7019 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr319996211 : Nat.Prime 319996211 := 
  lucas 2 [2, 5, 47, 97, 7019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr97, pr7019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item357543804487763657 : Extra.Classified 357543804487763657 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 3271, 3673, 319996211] ⟨pr3, pr31, pr3271, pr3673, pr319996211, trivial⟩ (by decide +kernel)⟩
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr257837 : Nat.Prime 257837 := 
  lucas 2 [2, 2, 73, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr92513491211 : Nat.Prime 92513491211 := 
  lucas 7 [2, 5, 7, 53, 61, 421, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr53, pr61, pr421, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item357801015500559121 : Extra.Classified 357801015500559121 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 257837, 92513491211] ⟨pr3, pr5, pr257837, pr92513491211, trivial⟩ (by decide +kernel)⟩
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr61409 : Nat.Prime 61409 := 
  lucas 3 [2, 2, 2, 2, 2, 19, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122819 : Nat.Prime 122819 := 
  lucas 2 [2, 61409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr346925846749 : Nat.Prime 346925846749 := 
  lucas 7 [2, 2, 3, 13, 19, 953, 122819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr19, pr953, pr122819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item358176998884916821 : Extra.Classified 358176998884916821 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [499, 2069, 346925846749] ⟨pr499, pr2069, pr346925846749, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr35026809136537 : Nat.Prime 35026809136537 := 
  lucas 31 [2, 2, 2, 3, 7, 19, 199, 271, 283, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr19, pr199, pr271, pr283, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item359410088550006173 : Extra.Classified 359410088550006173 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [31, 331, 35026809136537] ⟨pr31, pr331, pr35026809136537, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr52667 : Nat.Prime 52667 := 
  lucas 2 [2, 17, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr398899859 : Nat.Prime 398899859 := 
  lucas 2 [2, 7, 541, 52667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr541, pr52667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77386572647 : Nat.Prime 77386572647 := 
  lucas 5 [2, 97, 398899859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr398899859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17114814406610521 : Nat.Prime 17114814406610521 := 
  lucas 7 [2, 2, 2, 3, 5, 19, 97, 77386572647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr19, pr97, pr77386572647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item359411102538825037 : Extra.Classified 359411102538825037 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 17114814406610521] ⟨pr3, pr7, pr17114814406610521, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1586513 : Nat.Prime 1586513 := 
  lucas 3 [2, 2, 2, 2, 229, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr229, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64444427767211 : Nat.Prime 64444427767211 := 
  lucas 6 [2, 5, 641, 6337, 1586513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr641, pr6337, pr1586513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17142217786078127 : Nat.Prime 17142217786078127 := 
  lucas 5 [2, 7, 19, 64444427767211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr64444427767211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item359986573507640699 : Extra.Classified 359986573507640699 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 17142217786078127] ⟨pr3, pr7, pr17142217786078127, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr153067 : Nat.Prime 153067 := 
  lucas 2 [2, 3, 97, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr39787541 : Nat.Prime 39787541 := 
  lucas 2 [2, 2, 5, 13, 137, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr137, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3520112213106767 : Nat.Prime 3520112213106767 := 
  lucas 5 [2, 17, 17, 153067, 39787541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr153067, pr39787541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item362571557949999049 : Extra.Classified 362571557949999049 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [103, 3520112213106767] ⟨pr103, pr3520112213106767, trivial⟩ (by decide +kernel)⟩
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr190579 : Nat.Prime 190579 := 
  lucas 2 [2, 3, 23, 1381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr1381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr10357 : Nat.Prime 10357 := 
  lucas 2 [2, 2, 3, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr310711 : Nat.Prime 310711 := 
  lucas 7 [2, 3, 5, 10357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr10357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item363500167823898583 : Extra.Classified 363500167823898583 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 149, 443, 190579, 310711] ⟨pr3, pr31, pr149, pr443, pr190579, pr310711, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr71947 : Nat.Prime 71947 := 
  lucas 2 [2, 3, 3, 7, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287789 : Nat.Prime 287789 := 
  lucas 2 [2, 2, 71947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr92809 : Nat.Prime 92809 := 
  lucas 14 [2, 2, 2, 3, 3, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1670563 : Nat.Prime 1670563 := 
  lucas 2 [2, 3, 3, 92809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr92809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item363695994158578321 : Extra.Classified 363695994158578321 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [277, 2731, 287789, 1670563] ⟨pr277, pr2731, pr287789, pr1670563, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr40847 : Nat.Prime 40847 := 
  lucas 5 [2, 13, 1571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160038547 : Nat.Prime 160038547 := 
  lucas 2 [2, 3, 653, 40847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr653, pr40847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7823 : Nat.Prime 7823 := by norm_num
theorem pr15647 : Nat.Prime 15647 := 
  lucas 5 [2, 7823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5008246289819 : Nat.Prime 5008246289819 := 
  lucas 2 [2, 15647, 160038547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15647, pr160038547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item363773969261003081 : Extra.Classified 363773969261003081 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 73, 199, 5008246289819] ⟨pr5, pr73, pr199, pr5008246289819, trivial⟩ (by decide +kernel)⟩
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr5171 : Nat.Prime 5171 := by norm_num
theorem pr558469 : Nat.Prime 558469 := 
  lucas 2 [2, 2, 3, 3, 3, 5171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96221 : Nat.Prime 96221 := 
  lucas 2 [2, 2, 5, 17, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577327 : Nat.Prime 577327 := 
  lucas 6 [2, 3, 96221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr96221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40412891 : Nat.Prime 40412891 := 
  lucas 7 [2, 5, 7, 577327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr577327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80825783 : Nat.Prime 80825783 := 
  lucas 5 [2, 40412891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40412891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item364133846161633241 : Extra.Classified 364133846161633241 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 2689, 558469, 80825783] ⟨pr3, pr2689, pr558469, pr80825783, trivial⟩ (by decide +kernel)⟩
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr4339 : Nat.Prime 4339 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr616139 : Nat.Prime 616139 := 
  lucas 2 [2, 71, 4339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr4339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22792213889 : Nat.Prime 22792213889 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 17, 17, 616139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr17, pr17, pr616139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item364238700613672873 : Extra.Classified 364238700613672873 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 1499, 1523, 22792213889] ⟨pr7, pr1499, pr1523, pr22792213889, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr163781 : Nat.Prime 163781 := 
  lucas 2 [2, 2, 5, 19, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30790829 : Nat.Prime 30790829 := 
  lucas 2 [2, 2, 47, 163781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr163781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304459717153 : Nat.Prime 304459717153 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 103, 30790829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr103, pr30790829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item366857213884925681 : Extra.Classified 366857213884925681 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 173, 199, 304459717153] ⟨pr5, pr7, pr173, pr199, pr304459717153, trivial⟩ (by decide +kernel)⟩
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr38431 : Nat.Prime 38431 := 
  lucas 6 [2, 3, 3, 5, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691759 : Nat.Prime 691759 := 
  lucas 3 [2, 3, 3, 38431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr38431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6343 : Nat.Prime 6343 := by norm_num
theorem pr70205237393 : Nat.Prime 70205237393 := 
  lucas 3 [2, 2, 2, 2, 6343, 691759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr6343, pr691759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item367267817609683589 : Extra.Classified 367267817609683589 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 137, 1091, 70205237393] ⟨pr5, pr7, pr137, pr1091, pr70205237393, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr1240193 : Nat.Prime 1240193 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 9689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr9689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr485899 : Nat.Prime 485899 := 
  lucas 2 [2, 3, 7, 23, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31097537 : Nat.Prime 31097537 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 485899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr485899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item367273042991296499 : Extra.Classified 367273042991296499 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [89, 107, 1240193, 31097537] ⟨pr89, pr107, pr1240193, pr31097537, trivial⟩ (by decide +kernel)⟩
theorem pr1999 : Nat.Prime 1999 := by norm_num
theorem pr35983 : Nat.Prime 35983 := 
  lucas 3 [2, 3, 3, 1999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr13513 : Nat.Prime 13513 := 
  lucas 5 [2, 2, 2, 3, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5026837 : Nat.Prime 5026837 := 
  lucas 2 [2, 2, 3, 31, 13513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr13513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr180966133 : Nat.Prime 180966133 := 
  lucas 5 [2, 2, 3, 3, 5026837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5026837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7600577587 : Nat.Prime 7600577587 := 
  lucas 2 [2, 3, 7, 180966133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr180966133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item367846179556017341 : Extra.Classified 367846179556017341 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 269, 35983, 7600577587] ⟨pr5, pr269, pr35983, pr7600577587, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [353482536960895603, 354012353469930703, 355291064561610137, 355736974902860839, 356161558522986407, 356417149733933521, 356438732073014749, 357378041708292791, 357543804487763657, 357801015500559121, 358176998884916821, 359410088550006173, 359411102538825037, 359986573507640699, 362571557949999049, 363500167823898583, 363695994158578321, 363773969261003081, 364133846161633241, 364238700613672873, 366857213884925681, 367267817609683589, 367273042991296499, 367846179556017341]
theorem checked : Safe Extra.Classified entries :=
  cons item353482536960895603 (
  cons item354012353469930703 (
  cons item355291064561610137 (
  cons item355736974902860839 (
  cons item356161558522986407 (
  cons item356417149733933521 (
  cons item356438732073014749 (
  cons item357378041708292791 (
  cons item357543804487763657 (
  cons item357801015500559121 (
  cons item358176998884916821 (
  cons item359410088550006173 (
  cons item359411102538825037 (
  cons item359986573507640699 (
  cons item362571557949999049 (
  cons item363500167823898583 (
  cons item363695994158578321 (
  cons item363773969261003081 (
  cons item364133846161633241 (
  cons item364238700613672873 (
  cons item366857213884925681 (
  cons item367267817609683589 (
  cons item367273042991296499 (
  cons item367846179556017341 (nil))))))))))))))))))))))))
end Sieve.Check15b10
