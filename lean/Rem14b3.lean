import Basic
namespace Sieve.Rem14b3
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr64793 : Nat.Prime 64793 := 
  lucas 3 [2, 2, 2, 7, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72827333 : Nat.Prime 72827333 := 
  lucas 2 [2, 2, 281, 64793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr281, pr64793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr24091 : Nat.Prime 24091 := 
  lucas 7 [2, 3, 5, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr38342477585887763 : Nat.Prime 38342477585887763 := 
  lucas 2 [2, 7, 7, 223, 24091, 72827333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr223, pr24091, pr72827333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38342477585887771 : Certify.Good 14 38342477585887771 :=
  ⟨3, by decide, by decide, by decide, success [38342477585887763] ⟨pr38342477585887763, trivial⟩ (by decide +kernel)⟩
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr14939 : Nat.Prime 14939 := 
  lucas 2 [2, 7, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6781 : Nat.Prime 6781 := by norm_num
theorem pr271241 : Nat.Prime 271241 := 
  lucas 3 [2, 2, 2, 5, 6781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr6781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr542483 : Nat.Prime 542483 := 
  lucas 2 [2, 271241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr271241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr761646133 : Nat.Prime 761646133 := 
  lucas 6 [2, 2, 3, 3, 3, 13, 542483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr542483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40062753396303383 : Certify.Good 14 40062753396303383 :=
  ⟨8, by decide, by decide, by decide, success [7, 503, 14939, 761646133] ⟨pr7, pr503, pr14939, pr761646133, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr3313 : Nat.Prime 3313 := by norm_num
theorem pr178903 : Nat.Prime 178903 := 
  lucas 3 [2, 3, 3, 3, 3313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr170326390181 : Nat.Prime 170326390181 := 
  lucas 2 [2, 2, 5, 181, 263, 178903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr181, pr263, pr178903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr5727395196226307 : Nat.Prime 5727395196226307 := 
  lucas 2 [2, 17, 23, 43, 170326390181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr23, pr43, pr170326390181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40091766373584157 : Certify.Good 14 40091766373584157 :=
  ⟨3, by decide, by decide, by decide, success [7, 5727395196226307] ⟨pr7, pr5727395196226307, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr554017 : Nat.Prime 554017 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 29, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17611092397 : Nat.Prime 17611092397 := 
  lucas 2 [2, 2, 3, 3, 883, 554017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr883, pr554017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40445687632231487 : Certify.Good 14 40445687632231487 :=
  ⟨12, by decide, by decide, by decide, success [1381, 1663, 17611092397] ⟨pr1381, pr1663, pr17611092397, trivial⟩ (by decide +kernel)⟩
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr51361 : Nat.Prime 51361 := 
  lucas 37 [2, 2, 2, 2, 2, 3, 5, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr900241 : Nat.Prime 900241 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 11, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr11, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5401447 : Nat.Prime 5401447 := 
  lucas 5 [2, 3, 900241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr900241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32408683 : Nat.Prime 32408683 := 
  lucas 5 [2, 3, 5401447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5401447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr324086831 : Nat.Prime 324086831 := 
  lucas 23 [2, 5, 32408683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr32408683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40498315927769107 : Certify.Good 14 40498315927769107 :=
  ⟨2, by decide, by decide, by decide, success [3, 811, 51361, 324086831] ⟨pr3, pr811, pr51361, pr324086831, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr15467 : Nat.Prime 15467 := 
  lucas 5 [2, 11, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123737 : Nat.Prime 123737 := 
  lucas 3 [2, 2, 2, 15467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr15467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr214237 : Nat.Prime 214237 := 
  lucas 2 [2, 2, 3, 3, 11, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40882432709637499 : Certify.Good 14 40882432709637499 :=
  ⟨4, by decide, by decide, by decide, success [3, 439, 1171, 123737, 214237] ⟨pr3, pr439, pr1171, pr123737, pr214237, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr749471 : Nat.Prime 749471 := 
  lucas 7 [2, 5, 149, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr149, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37473551 : Nat.Prime 37473551 := 
  lucas 11 [2, 5, 5, 749471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr749471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41584140789830473 : Certify.Good 14 41584140789830473 :=
  ⟨7, by decide, by decide, by decide, success [5, 7, 97, 311, 1051, 37473551] ⟨pr5, pr7, pr97, pr311, pr1051, pr37473551, trivial⟩ (by decide +kernel)⟩
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr1199467 : Nat.Prime 1199467 := 
  lucas 2 [2, 3, 3, 37, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr46619 : Nat.Prime 46619 := 
  lucas 6 [2, 11, 13, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1957999 : Nat.Prime 1957999 := 
  lucas 3 [2, 3, 7, 46619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr46619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5047721423 : Nat.Prime 5047721423 := 
  lucas 5 [2, 1289, 1957999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1289, pr1957999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42382026904570789 : Certify.Good 14 42382026904570789 :=
  ⟨1, by decide, by decide, by decide, success [7, 1199467, 5047721423] ⟨pr7, pr1199467, pr5047721423, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr34439 : Nat.Prime 34439 := 
  lucas 11 [2, 67, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68879 : Nat.Prime 68879 := 
  lucas 13 [2, 34439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr34439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39521 : Nat.Prime 39521 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11698217 : Nat.Prime 11698217 := 
  lucas 3 [2, 2, 2, 37, 39521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr39521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr124118082371 : Nat.Prime 124118082371 := 
  lucas 2 [2, 5, 1061, 11698217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1061, pr11698217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42745646978160673 : Certify.Good 14 42745646978160673 :=
  ⟨7, by decide, by decide, by decide, success [5, 68879, 124118082371] ⟨pr5, pr68879, pr124118082371, trivial⟩ (by decide +kernel)⟩
theorem pr7057 : Nat.Prime 7057 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr83557 : Nat.Prime 83557 := 
  lucas 2 [2, 2, 3, 3, 11, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3407 : Nat.Prime 3407 := by norm_num
theorem pr2277429593 : Nat.Prime 2277429593 := 
  lucas 3 [2, 2, 2, 3407, 83557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3407, pr83557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31884014303 : Nat.Prime 31884014303 := 
  lucas 5 [2, 7, 2277429593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2277429593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6121730746177 : Nat.Prime 6121730746177 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 31884014303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr31884014303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43201053875787473 : Certify.Good 14 43201053875787473 :=
  ⟨14, by decide, by decide, by decide, success [7057, 6121730746177] ⟨pr7057, pr6121730746177, trivial⟩ (by decide +kernel)⟩
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr3690611 : Nat.Prime 3690611 := 
  lucas 2 [2, 5, 7, 11, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr89753 : Nat.Prime 89753 := 
  lucas 3 [2, 2, 2, 13, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16155541 : Nat.Prime 16155541 := 
  lucas 6 [2, 2, 3, 3, 5, 89753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr89753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr581599477 : Nat.Prime 581599477 := 
  lucas 2 [2, 2, 3, 3, 16155541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr16155541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item45075605975619403 : Certify.Good 14 45075605975619403 :=
  ⟨4, by decide, by decide, by decide, success [3, 7, 3690611, 581599477] ⟨pr3, pr7, pr3690611, pr581599477, trivial⟩ (by decide +kernel)⟩
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr66919 : Nat.Prime 66919 := 
  lucas 6 [2, 3, 19, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr28069 : Nat.Prime 28069 := 
  lucas 7 [2, 2, 3, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr336829 : Nat.Prime 336829 := 
  lucas 6 [2, 2, 3, 28069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr28069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69469080860783 : Nat.Prime 69469080860783 := 
  lucas 5 [2, 23, 67, 66919, 336829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr67, pr66919, pr336829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item45780124287257021 : Certify.Good 14 45780124287257021 :=
  ⟨10, by decide, by decide, by decide, success [659, 69469080860783] ⟨pr659, pr69469080860783, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr15761 : Nat.Prime 15761 := 
  lucas 3 [2, 2, 2, 2, 5, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr42101 : Nat.Prime 42101 := 
  lucas 2 [2, 2, 5, 5, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr387244999 : Nat.Prime 387244999 := 
  lucas 3 [2, 3, 3, 7, 73, 42101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr73, pr42101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11617349971 : Nat.Prime 11617349971 := 
  lucas 12 [2, 3, 5, 387244999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr387244999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139408199653 : Nat.Prime 139408199653 := 
  lucas 2 [2, 2, 3, 11617349971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11617349971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46141465329350617 : Certify.Good 14 46141465329350617 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 15761, 139408199653] ⟨pr3, pr7, pr15761, pr139408199653, trivial⟩ (by decide +kernel)⟩
theorem pr2341 : Nat.Prime 2341 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr48539 : Nat.Prime 48539 := 
  lucas 2 [2, 7, 3467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr388313 : Nat.Prime 388313 := 
  lucas 3 [2, 2, 2, 48539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr48539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6689494398037051 : Nat.Prime 6689494398037051 := 
  lucas 2 [2, 3, 3, 3, 3, 5, 5, 23, 79, 2341, 388313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr5, pr23, pr79, pr2341, pr388313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item46826460786275741 : Certify.Good 14 46826460786275741 :=
  ⟨14, by decide, by decide, by decide, success [7, 6689494398037051] ⟨pr7, pr6689494398037051, trivial⟩ (by decide +kernel)⟩
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr38047 : Nat.Prime 38047 := 
  lucas 3 [2, 3, 17, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr2999 : Nat.Prime 2999 := by norm_num
theorem pr7833389 : Nat.Prime 7833389 := 
  lucas 2 [2, 2, 653, 2999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr653, pr2999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47327969826789133 : Certify.Good 14 47327969826789133 :=
  ⟨4, by decide, by decide, by decide, success [3, 43, 1231, 38047, 7833389] ⟨pr3, pr43, pr1231, pr38047, pr7833389, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr294169 : Nat.Prime 294169 := 
  lucas 11 [2, 2, 2, 3, 7, 17, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr17, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr6871 : Nat.Prime 6871 := by norm_num
theorem pr2095874873 : Nat.Prime 2095874873 := 
  lucas 3 [2, 2, 2, 7, 13, 419, 6871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr419, pr6871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47473688994696353 : Certify.Good 14 47473688994696353 :=
  ⟨2, by decide, by decide, by decide, success [7, 11, 294169, 2095874873] ⟨pr7, pr11, pr294169, pr2095874873, trivial⟩ (by decide +kernel)⟩
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr12781 : Nat.Prime 12781 := 
  lucas 2 [2, 2, 3, 3, 5, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr41957 : Nat.Prime 41957 := 
  lucas 2 [2, 2, 17, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46824013 : Nat.Prime 46824013 := 
  lucas 2 [2, 2, 3, 3, 31, 41957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr41957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item47819763329775473 : Certify.Good 14 47819763329775473 :=
  ⟨3, by decide, by decide, by decide, success [3, 5, 7, 761, 12781, 46824013] ⟨pr3, pr5, pr7, pr761, pr12781, pr46824013, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr3911 : Nat.Prime 3911 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr30829 : Nat.Prime 30829 := 
  lucas 2 [2, 2, 3, 7, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr63391 : Nat.Prime 63391 := 
  lucas 3 [2, 3, 5, 2113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1141039 : Nat.Prime 1141039 := 
  lucas 6 [2, 3, 3, 63391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr63391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item48014583864244321 : Certify.Good 14 48014583864244321 :=
  ⟨9, by decide, by decide, by decide, success [349, 3911, 30829, 1141039] ⟨pr349, pr3911, pr30829, pr1141039, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr10529 : Nat.Prime 10529 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr17581 : Nat.Prime 17581 := 
  lucas 10 [2, 2, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5981 : Nat.Prime 5981 := by norm_num
theorem pr394747 : Nat.Prime 394747 := 
  lucas 2 [2, 3, 11, 5981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr5981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49031147562527729 : Certify.Good 14 49031147562527729 :=
  ⟨4, by decide, by decide, by decide, success [11, 61, 10529, 17581, 394747] ⟨pr11, pr61, pr10529, pr17581, pr394747, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr305069 : Nat.Prime 305069 := 
  lucas 2 [2, 2, 53, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6703 : Nat.Prime 6703 := by norm_num
theorem pr26813 : Nat.Prime 26813 := 
  lucas 2 [2, 2, 6703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr321757 : Nat.Prime 321757 := 
  lucas 2 [2, 2, 3, 26813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr26813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32175701 : Nat.Prime 32175701 := 
  lucas 2 [2, 2, 5, 5, 321757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr321757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49697440604340439 : Certify.Good 14 49697440604340439 :=
  ⟨13, by decide, by decide, by decide, success [61, 83, 305069, 32175701] ⟨pr61, pr83, pr305069, pr32175701, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr22367 : Nat.Prime 22367 := 
  lucas 5 [2, 53, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr805213 : Nat.Prime 805213 := 
  lucas 2 [2, 2, 3, 3, 22367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr22367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr260441 : Nat.Prime 260441 := 
  lucas 3 [2, 2, 2, 5, 17, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1562647 : Nat.Prime 1562647 := 
  lucas 3 [2, 3, 260441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr260441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15099164145733 : Nat.Prime 15099164145733 := 
  lucas 2 [2, 2, 3, 805213, 1562647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr805213, pr1562647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item50808687350392057 : Certify.Good 14 50808687350392057 :=
  ⟨9, by decide, by decide, by decide, success [5, 673, 15099164145733] ⟨pr5, pr673, pr15099164145733, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr26339 : Nat.Prime 26339 := 
  lucas 2 [2, 13, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1003771 : Nat.Prime 1003771 := 
  lucas 3 [2, 3, 3, 5, 19, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr413553653 : Nat.Prime 413553653 := 
  lucas 2 [2, 2, 103, 1003771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr103, pr1003771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51031782586929523 : Certify.Good 14 51031782586929523 :=
  ⟨7, by decide, by decide, by decide, success [5, 937, 26339, 413553653] ⟨pr5, pr937, pr26339, pr413553653, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [38342477585887771, 40062753396303383, 40091766373584157, 40445687632231487, 40498315927769107, 40882432709637499, 41584140789830473, 42382026904570789, 42745646978160673, 43201053875787473, 45075605975619403, 45780124287257021, 46141465329350617, 46826460786275741, 47327969826789133, 47473688994696353, 47819763329775473, 48014583864244321, 49031147562527729, 49697440604340439, 50808687350392057, 51031782586929523]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item38342477585887771 (
  cons item40062753396303383 (
  cons item40091766373584157 (
  cons item40445687632231487 (
  cons item40498315927769107 (
  cons item40882432709637499 (
  cons item41584140789830473 (
  cons item42382026904570789 (
  cons item42745646978160673 (
  cons item43201053875787473 (
  cons item45075605975619403 (
  cons item45780124287257021 (
  cons item46141465329350617 (
  cons item46826460786275741 (
  cons item47327969826789133 (
  cons item47473688994696353 (
  cons item47819763329775473 (
  cons item48014583864244321 (
  cons item49031147562527729 (
  cons item49697440604340439 (
  cons item50808687350392057 (
  cons item51031782586929523 (nil))))))))))))))))))))))
end Sieve.Rem14b3
