import Extra
namespace Sieve.Check15b31
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31976579 : Nat.Prime 31976579 := 
  lucas 2 [2, 23, 389, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr389, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr386277074321 : Nat.Prime 386277074321 := 
  lucas 3 [2, 2, 2, 2, 5, 151, 31976579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr151, pr31976579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr61909 : Nat.Prime 61909 := 
  lucas 6 [2, 2, 3, 7, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47828054788277579 : Nat.Prime 47828054788277579 := 
  lucas 2 [2, 61909, 386277074321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61909, pr386277074321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95656109576555159 : Nat.Prime 95656109576555159 := 
  lucas 7 [2, 47828054788277579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47828054788277579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item669592767035886241 : Extra.Classified 669592767035886241 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 95656109576555159] ⟨pr7, pr95656109576555159, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr9547 : Nat.Prime 9547 := by norm_num
theorem pr4907159 : Nat.Prime 4907159 := 
  lucas 11 [2, 257, 9547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr257, pr9547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9814319 : Nat.Prime 9814319 := 
  lucas 7 [2, 4907159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4907159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6287 : Nat.Prime 6287 := by norm_num
theorem pr9995825015586001 : Nat.Prime 9995825015586001 := 
  lucas 23 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 6287, 9814319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr5, pr5, pr6287, pr9814319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item669720276044262083 : Extra.Classified 669720276044262083 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [67, 9995825015586001] ⟨pr67, pr9995825015586001, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr30649 : Nat.Prime 30649 := 
  lucas 7 [2, 2, 2, 3, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr137369 : Nat.Prime 137369 := 
  lucas 6 [2, 2, 2, 7, 11, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr11, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1098953 : Nat.Prime 1098953 := 
  lucas 3 [2, 2, 2, 137369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr137369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item671033919579191291 : Extra.Classified 671033919579191291 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 29, 31, 83, 89, 30649, 1098953] ⟨pr3, pr29, pr31, pr83, pr89, pr30649, pr1098953, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr8933 : Nat.Prime 8933 := by norm_num
theorem pr247461967 : Nat.Prime 247461967 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 3, 19, 8933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr19, pr8933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73416026521693 : Nat.Prime 73416026521693 := 
  lucas 2 [2, 2, 3, 3, 3, 41, 67, 247461967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr41, pr67, pr247461967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item672417386912186203 : Extra.Classified 672417386912186203 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 43, 71, 73416026521693] ⟨pr3, pr43, pr71, pr73416026521693, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr15149 : Nat.Prime 15149 := 
  lucas 2 [2, 2, 7, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181789 : Nat.Prime 181789 := 
  lucas 2 [2, 2, 3, 15149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr15149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr157141 : Nat.Prime 157141 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr500651227 : Nat.Prime 500651227 := 
  lucas 2 [2, 3, 3, 3, 59, 157141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr59, pr157141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item674678523214530587 : Extra.Classified 674678523214530587 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 353, 181789, 500651227] ⟨pr3, pr7, pr353, pr181789, pr500651227, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr7789 : Nat.Prime 7789 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10303 : Nat.Prime 10303 := 
  lucas 3 [2, 3, 17, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41213 : Nat.Prime 41213 := 
  lucas 2 [2, 2, 10303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr10303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134823383941 : Nat.Prime 134823383941 := 
  lucas 18 [2, 2, 3, 5, 7, 7789, 41213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7789, pr41213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50154298826053 : Nat.Prime 50154298826053 := 
  lucas 2 [2, 2, 3, 31, 134823383941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr134823383941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item675127016497500457 : Extra.Classified 675127016497500457 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 641, 50154298826053] ⟨pr3, pr7, pr641, pr50154298826053, trivial⟩ (by decide +kernel)⟩
theorem pr2293 : Nat.Prime 2293 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr118249 : Nat.Prime 118249 := 
  lucas 17 [2, 2, 2, 3, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2601479 : Nat.Prime 2601479 := 
  lucas 11 [2, 11, 118249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr118249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr37738397 : Nat.Prime 37738397 := 
  lucas 2 [2, 2, 29, 263, 1237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr263, pr1237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item675350277702156373 : Extra.Classified 675350277702156373 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 2293, 2601479, 37738397] ⟨pr3, pr2293, pr2601479, pr37738397, trivial⟩ (by decide +kernel)⟩
theorem pr6079 : Nat.Prime 6079 := by norm_num
theorem pr23635153 : Nat.Prime 23635153 := 
  lucas 41 [2, 2, 2, 2, 3, 3, 3, 3, 3, 6079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr6079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr200573 : Nat.Prime 200573 := 
  lucas 2 [2, 2, 41, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr921833509 : Nat.Prime 921833509 := 
  lucas 2 [2, 2, 3, 383, 200573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr383, pr200573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item675417956797998191 : Extra.Classified 675417956797998191 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [31, 23635153, 921833509] ⟨pr31, pr23635153, pr921833509, trivial⟩ (by decide +kernel)⟩
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr10799 : Nat.Prime 10799 := 
  lucas 19 [2, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr403003 : Nat.Prime 403003 := 
  lucas 2 [2, 3, 3, 3, 17, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223502821712333 : Nat.Prime 223502821712333 := 
  lucas 2 [2, 2, 37, 347, 10799, 403003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr347, pr10799, pr403003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item676543041323232007 : Extra.Classified 676543041323232007 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 1009, 223502821712333] ⟨pr3, pr1009, pr223502821712333, trivial⟩ (by decide +kernel)⟩
theorem pr3889 : Nat.Prime 3889 := by norm_num
theorem pr855581 : Nat.Prime 855581 := 
  lucas 2 [2, 2, 5, 11, 3889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr3889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr404449 : Nat.Prime 404449 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 11, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2054600921 : Nat.Prime 2054600921 := 
  lucas 6 [2, 2, 2, 5, 127, 404449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr127, pr404449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item676782841577188889 : Extra.Classified 676782841577188889 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 11, 855581, 2054600921] ⟨pr5, pr7, pr11, pr855581, pr2054600921, trivial⟩ (by decide +kernel)⟩
theorem pr7187 : Nat.Prime 7187 := by norm_num
theorem pr7411 : Nat.Prime 7411 := by norm_num
theorem pr296441 : Nat.Prime 296441 := 
  lucas 3 [2, 2, 2, 5, 7411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr106008157 : Nat.Prime 106008157 := 
  lucas 2 [2, 2, 3, 3, 3, 751, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr751, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item677557962496819021 : Extra.Classified 677557962496819021 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7187, 296441, 106008157] ⟨pr3, pr7187, pr296441, pr106008157, trivial⟩ (by decide +kernel)⟩
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr29531 : Nat.Prime 29531 := 
  lucas 2 [2, 5, 2953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr772767209 : Nat.Prime 772767209 := 
  lucas 3 [2, 2, 2, 3271, 29531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3271, pr29531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr12491 : Nat.Prime 12491 := 
  lucas 2 [2, 5, 1249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149893 : Nat.Prime 149893 := 
  lucas 2 [2, 2, 3, 12491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr12491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr877773409 : Nat.Prime 877773409 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 61, 149893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr61, pr149893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item678314507407345489 : Extra.Classified 678314507407345489 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [772767209, 877773409] ⟨pr772767209, pr877773409, trivial⟩ (by decide +kernel)⟩
theorem pr5393 : Nat.Prime 5393 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr56857 : Nat.Prime 56857 := 
  lucas 7 [2, 2, 2, 3, 23, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5569 : Nat.Prime 5569 := by norm_num
theorem pr221267509 : Nat.Prime 221267509 := 
  lucas 6 [2, 2, 3, 7, 11, 43, 5569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr43, pr5569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125806067592131 : Nat.Prime 125806067592131 := 
  lucas 2 [2, 5, 56857, 221267509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr56857, pr221267509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item678472122524362499 : Extra.Classified 678472122524362499 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5393, 125806067592131] ⟨pr5393, pr125806067592131, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2939 : Nat.Prime 2939 := by norm_num
theorem pr10727351 : Nat.Prime 10727351 := 
  lucas 13 [2, 5, 5, 73, 2939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr73, pr2939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr1387601 : Nat.Prime 1387601 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 3469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr3469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111008081 : Nat.Prime 111008081 := 
  lucas 3 [2, 2, 2, 2, 5, 1387601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr1387601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3330242431 : Nat.Prime 3330242431 := 
  lucas 3 [2, 3, 5, 111008081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr111008081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item678768909976175467 : Extra.Classified 678768909976175467 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [19, 10727351, 3330242431] ⟨pr19, pr10727351, pr3330242431, trivial⟩ (by decide +kernel)⟩
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr128551 : Nat.Prime 128551 := 
  lucas 11 [2, 3, 5, 5, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr346751 : Nat.Prime 346751 := 
  lucas 11 [2, 5, 5, 5, 19, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr19, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr693503 : Nat.Prime 693503 := 
  lucas 5 [2, 346751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr346751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1387007 : Nat.Prime 1387007 := 
  lucas 5 [2, 693503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr693503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1192826021 : Nat.Prime 1192826021 := 
  lucas 2 [2, 2, 5, 43, 1387007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr43, pr1387007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item681591756434679479 : Extra.Classified 681591756434679479 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 127, 128551, 1192826021] ⟨pr5, pr7, pr127, pr128551, pr1192826021, trivial⟩ (by decide +kernel)⟩
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr51521 : Nat.Prime 51521 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4073 : Nat.Prime 4073 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr225584669545199 : Nat.Prime 225584669545199 := 
  lucas 37 [2, 347, 1549, 4073, 51521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr347, pr1549, pr4073, pr51521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item681942456035140673 : Extra.Classified 681942456035140673 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3023, 225584669545199] ⟨pr3023, pr225584669545199, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr149441 : Nat.Prime 149441 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278259143 : Nat.Prime 278259143 := 
  lucas 7 [2, 7, 7, 19, 149441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr19, pr149441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item682822185429611081 : Extra.Classified 682822185429611081 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 31, 97, 227, 719, 278259143] ⟨pr5, pr31, pr97, pr227, pr719, pr278259143, trivial⟩ (by decide +kernel)⟩
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr162229 : Nat.Prime 162229 := 
  lucas 6 [2, 2, 3, 11, 1229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr4655809 : Nat.Prime 4655809 := 
  lucas 23 [2, 2, 2, 2, 2, 2, 3, 3, 59, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr59, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1405225583999 : Nat.Prime 1405225583999 := 
  lucas 23 [2, 229, 659, 4655809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr229, pr659, pr4655809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item683905023799722337 : Extra.Classified 683905023799722337 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 162229, 1405225583999] ⟨pr3, pr162229, pr1405225583999, trivial⟩ (by decide +kernel)⟩
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2214349 : Nat.Prime 2214349 := 
  lucas 2 [2, 2, 3, 23, 71, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr71, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr20029 : Nat.Prime 20029 := 
  lucas 2 [2, 2, 3, 1669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21471089 : Nat.Prime 21471089 := 
  lucas 3 [2, 2, 2, 2, 67, 20029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr67, pr20029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item684783209620647607 : Extra.Classified 684783209620647607 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 4801, 2214349, 21471089] ⟨pr3, pr4801, pr2214349, pr21471089, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr16567 : Nat.Prime 16567 := 
  lucas 3 [2, 3, 11, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7561 : Nat.Prime 7561 := by norm_num
theorem pr75611 : Nat.Prime 75611 := 
  lucas 2 [2, 5, 7561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr1462247 : Nat.Prime 1462247 := 
  lucas 5 [2, 787, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr787, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr546880379 : Nat.Prime 546880379 := 
  lucas 2 [2, 11, 17, 1462247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr1462247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item685048305099955007 : Extra.Classified 685048305099955007 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [16567, 75611, 546880379] ⟨pr16567, pr75611, pr546880379, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr13711 : Nat.Prime 13711 := 
  lucas 6 [2, 3, 5, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82267 : Nat.Prime 82267 := 
  lucas 2 [2, 3, 13711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr439634849 : Nat.Prime 439634849 := 
  lucas 3 [2, 2, 2, 2, 2, 167, 82267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr167, pr82267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr27953 : Nat.Prime 27953 := 
  lucas 3 [2, 2, 2, 2, 1747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25157701 : Nat.Prime 25157701 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 27953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr27953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22120404160644299 : Nat.Prime 22120404160644299 := 
  lucas 2 [2, 25157701, 439634849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25157701, pr439634849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item685732528979975317 : Extra.Classified 685732528979975317 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 22120404160644299] ⟨pr31, pr22120404160644299, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1351841 : Nat.Prime 1351841 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 7, 17, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr17, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2703683 : Nat.Prime 2703683 := 
  lucas 2 [2, 1351841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1351841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64888393 : Nat.Prime 64888393 := 
  lucas 5 [2, 2, 2, 3, 2703683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2703683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr143249 : Nat.Prime 143249 := 
  lucas 3 [2, 2, 2, 2, 7, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98841811 : Nat.Prime 98841811 := 
  lucas 3 [2, 3, 5, 23, 143249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr143249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item686264431638978553 : Extra.Classified 686264431638978553 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [107, 64888393, 98841811] ⟨pr107, pr64888393, pr98841811, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr6779 : Nat.Prime 6779 := by norm_num
theorem pr23201 : Nat.Prime 23201 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item686516874427960123 : Extra.Classified 686516874427960123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 113, 647, 2843, 6779, 23201] ⟨pr3, pr7, pr113, pr647, pr2843, pr6779, pr23201, trivial⟩ (by decide +kernel)⟩
theorem pr4423 : Nat.Prime 4423 := by norm_num
theorem pr3947 : Nat.Prime 3947 := by norm_num
theorem pr118411 : Nat.Prime 118411 := 
  lucas 2 [2, 3, 5, 3947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr3947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr2985100102973 : Nat.Prime 2985100102973 := 
  lucas 2 [2, 2, 13, 167, 2903, 118411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr167, pr2903, pr118411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5970200205947 : Nat.Prime 5970200205947 := 
  lucas 2 [2, 2985100102973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2985100102973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155225205354623 : Nat.Prime 155225205354623 := 
  lucas 5 [2, 13, 5970200205947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr5970200205947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item686561083283505721 : Extra.Classified 686561083283505721 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [4423, 155225205354623] ⟨pr4423, pr155225205354623, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [669592767035886241, 669720276044262083, 671033919579191291, 672417386912186203, 674678523214530587, 675127016497500457, 675350277702156373, 675417956797998191, 676543041323232007, 676782841577188889, 677557962496819021, 678314507407345489, 678472122524362499, 678768909976175467, 681591756434679479, 681942456035140673, 682822185429611081, 683905023799722337, 684783209620647607, 685048305099955007, 685732528979975317, 686264431638978553, 686516874427960123, 686561083283505721]
theorem checked : Safe Extra.Classified entries :=
  cons item669592767035886241 (
  cons item669720276044262083 (
  cons item671033919579191291 (
  cons item672417386912186203 (
  cons item674678523214530587 (
  cons item675127016497500457 (
  cons item675350277702156373 (
  cons item675417956797998191 (
  cons item676543041323232007 (
  cons item676782841577188889 (
  cons item677557962496819021 (
  cons item678314507407345489 (
  cons item678472122524362499 (
  cons item678768909976175467 (
  cons item681591756434679479 (
  cons item681942456035140673 (
  cons item682822185429611081 (
  cons item683905023799722337 (
  cons item684783209620647607 (
  cons item685048305099955007 (
  cons item685732528979975317 (
  cons item686264431638978553 (
  cons item686516874427960123 (
  cons item686561083283505721 (nil))))))))))))))))))))))))
end Sieve.Check15b31
