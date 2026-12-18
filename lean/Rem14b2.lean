import Basic
namespace Sieve.Rem14b2
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2184727 : Nat.Prime 2184727 := 
  lucas 5 [2, 3, 41, 83, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr83, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr314189 : Nat.Prime 314189 := 
  lucas 2 [2, 2, 7, 7, 7, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr628379 : Nat.Prime 628379 := 
  lucas 2 [2, 314189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr314189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr728919641 : Nat.Prime 728919641 := 
  lucas 3 [2, 2, 2, 5, 29, 628379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr29, pr628379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27072337148891183 : Certify.Good 14 27072337148891183 :=
  ⟨6, by decide, by decide, by decide, success [17, 2184727, 728919641] ⟨pr17, pr2184727, pr728919641, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr13417 : Nat.Prime 13417 := 
  lucas 5 [2, 2, 2, 3, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr17443 : Nat.Prime 17443 := 
  lucas 2 [2, 3, 3, 3, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr55119881 : Nat.Prime 55119881 := 
  lucas 3 [2, 2, 2, 5, 79, 17443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr79, pr17443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4409590481 : Nat.Prime 4409590481 := 
  lucas 6 [2, 2, 2, 2, 5, 55119881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr55119881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28339304756634407 : Certify.Good 14 28339304756634407 :=
  ⟨10, by decide, by decide, by decide, success [479, 13417, 4409590481] ⟨pr479, pr13417, pr4409590481, trivial⟩ (by decide +kernel)⟩
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr13627 : Nat.Prime 13627 := 
  lucas 2 [2, 3, 3, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8971 : Nat.Prime 8971 := by norm_num
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4306987 : Nat.Prime 4306987 := 
  lucas 2 [2, 3, 3, 3, 47, 1697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr47, pr1697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2086450940359 : Nat.Prime 2086450940359 := 
  lucas 3 [2, 3, 3, 3, 8971, 4306987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr8971, pr4306987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28432066964276189 : Certify.Good 14 28432066964276189 :=
  ⟨12, by decide, by decide, by decide, success [13627, 2086450940359] ⟨pr13627, pr2086450940359, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr82891 : Nat.Prime 82891 := 
  lucas 2 [2, 3, 3, 3, 5, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4807679 : Nat.Prime 4807679 := 
  lucas 7 [2, 29, 82891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr82891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1442303701 : Nat.Prime 1442303701 := 
  lucas 10 [2, 2, 3, 5, 5, 4807679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr4807679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74999792453 : Nat.Prime 74999792453 := 
  lucas 2 [2, 2, 13, 1442303701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1442303701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149999584907 : Nat.Prime 149999584907 := 
  lucas 2 [2, 74999792453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr74999792453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28530671047235939 : Certify.Good 14 28530671047235939 :=
  ⟨2, by decide, by decide, by decide, success [5, 109, 349, 149999584907] ⟨pr5, pr109, pr349, pr149999584907, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr5051 : Nat.Prime 5051 := by norm_num
theorem pr38321 : Nat.Prime 38321 := 
  lucas 3 [2, 2, 2, 2, 5, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28762676516639587 : Certify.Good 14 28762676516639587 :=
  ⟨7, by decide, by decide, by decide, success [113, 1123, 1171, 5051, 38321] ⟨pr113, pr1123, pr1171, pr5051, pr38321, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr137688203 : Nat.Prime 137688203 := 
  lucas 2 [2, 17, 83, 97, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr83, pr97, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr1909184622799 : Nat.Prime 1909184622799 := 
  lucas 21 [2, 3, 2311, 137688203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2311, pr137688203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item29086427728359149 : Certify.Good 14 29086427728359149 :=
  ⟨14, by decide, by decide, by decide, success [5, 11, 277, 1909184622799] ⟨pr5, pr11, pr277, pr1909184622799, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr66851 : Nat.Prime 66851 := 
  lucas 2 [2, 5, 5, 7, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063465709 : Nat.Prime 1063465709 := 
  lucas 2 [2, 2, 41, 97, 66851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr97, pr66851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item30163193822129285 : Certify.Good 14 30163193822129285 :=
  ⟨2, by decide, by decide, by decide, success [31, 53, 61, 283, 1063465709] ⟨pr31, pr53, pr61, pr283, pr1063465709, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr239423 : Nat.Prime 239423 := 
  lucas 5 [2, 59, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr33469 : Nat.Prime 33469 := 
  lucas 2 [2, 2, 3, 2789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11781089 : Nat.Prime 11781089 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 33469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr33469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item30601380173714687 : Certify.Good 14 30601380173714687 :=
  ⟨14, by decide, by decide, by decide, success [19, 571, 239423, 11781089] ⟨pr19, pr571, pr239423, pr11781089, trivial⟩ (by decide +kernel)⟩
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr1485191027 : Nat.Prime 1485191027 := 
  lucas 2 [2, 11, 11, 11, 17, 37, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr11, pr17, pr37, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20792674379 : Nat.Prime 20792674379 := 
  lucas 2 [2, 7, 1485191027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1485191027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31158924568673591 : Certify.Good 14 31158924568673591 :=
  ⟨2, by decide, by decide, by decide, success [7, 97, 2207, 20792674379] ⟨pr7, pr97, pr2207, pr20792674379, trivial⟩ (by decide +kernel)⟩
theorem pr28289 : Nat.Prime 28289 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24511033 : Nat.Prime 24511033 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 7, 13, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr13, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9363214607 : Nat.Prime 9363214607 := 
  lucas 5 [2, 191, 24511033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr191, pr24511033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31520241384073339 : Certify.Good 14 31520241384073339 :=
  ⟨1, by decide, by decide, by decide, success [7, 17, 28289, 9363214607] ⟨pr7, pr17, pr28289, pr9363214607, trivial⟩ (by decide +kernel)⟩
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr36761 : Nat.Prime 36761 := 
  lucas 6 [2, 2, 2, 5, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73523 : Nat.Prime 73523 := 
  lucas 2 [2, 36761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr36761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4751 : Nat.Prime 4751 := by norm_num
theorem pr1397231093 : Nat.Prime 1397231093 := 
  lucas 2 [2, 2, 4751, 73523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4751, pr73523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr25345772027021 : Nat.Prime 25345772027021 := 
  lucas 7 [2, 2, 5, 907, 1397231093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr907, pr1397231093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304149264324253 : Nat.Prime 304149264324253 := 
  lucas 6 [2, 2, 3, 25345772027021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr25345772027021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31935672754047589 : Certify.Good 14 31935672754047589 :=
  ⟨10, by decide, by decide, by decide, success [3, 5, 7, 304149264324253] ⟨pr3, pr5, pr7, pr304149264324253, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr27191 : Nat.Prime 27191 := 
  lucas 26 [2, 5, 2719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr588043 : Nat.Prime 588043 := 
  lucas 2 [2, 3, 3, 7, 13, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr16738055953 : Nat.Prime 16738055953 := 
  lucas 5 [2, 2, 2, 2, 3, 593, 588043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr593, pr588043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32313838038680657 : Certify.Good 14 32313838038680657 :=
  ⟨10, by decide, by decide, by decide, success [71, 27191, 16738055953] ⟨pr71, pr27191, pr16738055953, trivial⟩ (by decide +kernel)⟩
theorem pr6329 : Nat.Prime 6329 := by norm_num
theorem pr12659 : Nat.Prime 12659 := 
  lucas 2 [2, 6329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr562019 : Nat.Prime 562019 := 
  lucas 2 [2, 97, 2897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr2897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58449977 : Nat.Prime 58449977 := 
  lucas 3 [2, 2, 2, 13, 562019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr562019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350699863 : Nat.Prime 350699863 := 
  lucas 3 [2, 3, 58449977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr58449977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2675839954691 : Nat.Prime 2675839954691 := 
  lucas 2 [2, 5, 7, 109, 350699863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr109, pr350699863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item33873457986433433 : Certify.Good 14 33873457986433433 :=
  ⟨6, by decide, by decide, by decide, success [12659, 2675839954691] ⟨pr12659, pr2675839954691, trivial⟩ (by decide +kernel)⟩
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr7433 : Nat.Prime 7433 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr78919 : Nat.Prime 78919 := 
  lucas 3 [2, 3, 7, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34048289246688571 : Certify.Good 14 34048289246688571 :=
  ⟨4, by decide, by decide, by decide, success [3, 5, 1597, 2423, 7433, 78919] ⟨pr3, pr5, pr1597, pr2423, pr7433, pr78919, trivial⟩ (by decide +kernel)⟩
theorem pr9293 : Nat.Prime 9293 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr16057 : Nat.Prime 16057 := 
  lucas 7 [2, 2, 2, 3, 3, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr163567 : Nat.Prime 163567 := 
  lucas 17 [2, 3, 3, 3, 13, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6542681 : Nat.Prime 6542681 := 
  lucas 6 [2, 2, 2, 5, 163567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr163567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34169933601881527 : Certify.Good 14 34169933601881527 :=
  ⟨13, by decide, by decide, by decide, success [5, 7, 9293, 16057, 6542681] ⟨pr5, pr7, pr9293, pr16057, pr6542681, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr438827 : Nat.Prime 438827 := 
  lucas 2 [2, 313, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr313, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr26681 : Nat.Prime 26681 := 
  lucas 6 [2, 2, 2, 5, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61686473 : Nat.Prime 61686473 := 
  lucas 3 [2, 2, 2, 17, 17, 26681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr17, pr26681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr370118839 : Nat.Prime 370118839 := 
  lucas 3 [2, 3, 61686473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61686473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item34919900048798459 : Certify.Good 14 34919900048798459 :=
  ⟨6, by decide, by decide, by decide, success [5, 43, 438827, 370118839] ⟨pr5, pr43, pr438827, pr370118839, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr81900451 : Nat.Prime 81900451 := 
  lucas 12 [2, 3, 3, 3, 5, 5, 19, 31, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr19, pr31, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6737 : Nat.Prime 6737 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr4500317 : Nat.Prime 4500317 := 
  lucas 2 [2, 2, 167, 6737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr167, pr6737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr432030433 : Nat.Prime 432030433 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 4500317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr4500317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item35383487308425299 : Certify.Good 14 35383487308425299 :=
  ⟨4, by decide, by decide, by decide, success [81900451, 432030433] ⟨pr81900451, pr432030433, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr18481 : Nat.Prime 18481 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr5578241 : Nat.Prime 5578241 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44625929 : Nat.Prime 44625929 := 
  lucas 3 [2, 2, 2, 5578241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5578241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36767368101584317 : Certify.Good 14 36767368101584317 :=
  ⟨11, by decide, by decide, by decide, success [109, 409, 18481, 44625929] ⟨pr109, pr409, pr18481, pr44625929, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr424867 : Nat.Prime 424867 := 
  lucas 5 [2, 3, 13, 13, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr390474016351 : Nat.Prime 390474016351 := 
  lucas 6 [2, 3, 5, 5, 11, 557, 424867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr557, pr424867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr170246671129037 : Nat.Prime 170246671129037 := 
  lucas 2 [2, 2, 109, 390474016351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr109, pr390474016351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item36943527635001157 : Certify.Good 14 36943527635001157 :=
  ⟨7, by decide, by decide, by decide, success [7, 31, 170246671129037] ⟨pr7, pr31, pr170246671129037, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr432613 : Nat.Prime 432613 := 
  lucas 2 [2, 2, 3, 3, 61, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr61, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68443 : Nat.Prime 68443 := 
  lucas 5 [2, 3, 11, 17, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273773 : Nat.Prime 273773 := 
  lucas 2 [2, 2, 68443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr68443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr5767302019 : Nat.Prime 5767302019 := 
  lucas 2 [2, 3, 3511, 273773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3511, pr273773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37425147425184737 : Certify.Good 14 37425147425184737 :=
  ⟨5, by decide, by decide, by decide, success [3, 5, 432613, 5767302019] ⟨pr3, pr5, pr432613, pr5767302019, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr26141 : Nat.Prime 26141 := 
  lucas 2 [2, 2, 5, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307051 : Nat.Prime 1307051 := 
  lucas 2 [2, 5, 5, 26141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr26141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr4153 : Nat.Prime 4153 := by norm_num
theorem pr16794733 : Nat.Prime 16794733 := 
  lucas 5 [2, 2, 3, 337, 4153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr337, pr4153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1914599563 : Nat.Prime 1914599563 := 
  lucas 2 [2, 3, 19, 16794733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr16794733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37537189101284791 : Certify.Good 14 37537189101284791 :=
  ⟨12, by decide, by decide, by decide, success [3, 5, 1307051, 1914599563] ⟨pr3, pr5, pr1307051, pr1914599563, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr8618131 : Nat.Prime 8618131 := 
  lucas 2 [2, 3, 3, 3, 5, 59, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr59, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137890097 : Nat.Prime 137890097 := 
  lucas 3 [2, 2, 2, 2, 8618131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8618131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8221 : Nat.Prime 8221 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr277195679 : Nat.Prime 277195679 := 
  lucas 13 [2, 23, 733, 8221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr733, pr8221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38222539065294959 : Certify.Good 14 38222539065294959 :=
  ⟨12, by decide, by decide, by decide, success [137890097, 277195679] ⟨pr137890097, pr277195679, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [27072337148891183, 28339304756634407, 28432066964276189, 28530671047235939, 28762676516639587, 29086427728359149, 30163193822129285, 30601380173714687, 31158924568673591, 31520241384073339, 31935672754047589, 32313838038680657, 33873457986433433, 34048289246688571, 34169933601881527, 34919900048798459, 35383487308425299, 36767368101584317, 36943527635001157, 37425147425184737, 37537189101284791, 38222539065294959]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item27072337148891183 (
  cons item28339304756634407 (
  cons item28432066964276189 (
  cons item28530671047235939 (
  cons item28762676516639587 (
  cons item29086427728359149 (
  cons item30163193822129285 (
  cons item30601380173714687 (
  cons item31158924568673591 (
  cons item31520241384073339 (
  cons item31935672754047589 (
  cons item32313838038680657 (
  cons item33873457986433433 (
  cons item34048289246688571 (
  cons item34169933601881527 (
  cons item34919900048798459 (
  cons item35383487308425299 (
  cons item36767368101584317 (
  cons item36943527635001157 (
  cons item37425147425184737 (
  cons item37537189101284791 (
  cons item38222539065294959 (nil))))))))))))))))))))))
end Sieve.Rem14b2
