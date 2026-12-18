import Basic
namespace Sieve.Rem14b13
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr1272983 : Nat.Prime 1272983 := 
  lucas 5 [2, 523, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr523, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr115201 : Nat.Prime 115201 := 
  lucas 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3456031 : Nat.Prime 3456031 := 
  lucas 13 [2, 3, 5, 115201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr115201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20736187 : Nat.Prime 20736187 := 
  lucas 2 [2, 3, 3456031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3456031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19160236789 : Nat.Prime 19160236789 := 
  lucas 6 [2, 2, 3, 7, 11, 20736187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr20736187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item170734589958601237 : Certify.Good 14 170734589958601237 :=
  ⟨7, by decide, by decide, by decide, success [7, 1272983, 19160236789] ⟨pr7, pr1272983, pr19160236789, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr49201 : Nat.Prime 49201 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr49613 : Nat.Prime 49613 := 
  lucas 2 [2, 2, 79, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr530333 : Nat.Prime 530333 := 
  lucas 2 [2, 2, 11, 17, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr17, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item172174849281420941 : Certify.Good 14 172174849281420941 :=
  ⟨14, by decide, by decide, by decide, success [7, 19, 49201, 49613, 530333] ⟨pr7, pr19, pr49201, pr49613, pr530333, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr117751 : Nat.Prime 117751 := 
  lucas 7 [2, 3, 5, 5, 5, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5953 : Nat.Prime 5953 := by norm_num
theorem pr3393211 : Nat.Prime 3393211 := 
  lucas 10 [2, 3, 5, 19, 5953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr5953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item172630097592494341 : Certify.Good 14 172630097592494341 :=
  ⟨6, by decide, by decide, by decide, success [3, 59, 2441, 117751, 3393211] ⟨pr3, pr59, pr2441, pr117751, pr3393211, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr19207 : Nat.Prime 19207 := 
  lucas 5 [2, 3, 3, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19591141 : Nat.Prime 19591141 := 
  lucas 2 [2, 2, 3, 5, 17, 19207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr19207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item172693110946572857 : Certify.Good 14 172693110946572857 :=
  ⟨2, by decide, by decide, by decide, success [7, 13, 53, 1103, 1657, 19591141] ⟨pr7, pr13, pr53, pr1103, pr1657, pr19591141, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr8623 : Nat.Prime 8623 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr25903354033 : Nat.Prime 25903354033 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 23, 907, 8623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr23, pr907, pr8623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2434915279103 : Nat.Prime 2434915279103 := 
  lucas 5 [2, 47, 25903354033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr25903354033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr306799325166979 : Nat.Prime 306799325166979 := 
  lucas 2 [2, 3, 3, 7, 2434915279103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr2434915279103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item173341618719343391 : Certify.Good 14 173341618719343391 :=
  ⟨8, by decide, by decide, by decide, success [5, 113, 306799325166979] ⟨pr5, pr113, pr306799325166979, trivial⟩ (by decide +kernel)⟩
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr5503063 : Nat.Prime 5503063 := 
  lucas 5 [2, 3, 607, 1511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr607, pr1511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr5171 : Nat.Prime 5171 := by norm_num
theorem pr62053 : Nat.Prime 62053 := 
  lucas 2 [2, 2, 3, 5171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95933939 : Nat.Prime 95933939 := 
  lucas 2 [2, 773, 62053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr773, pr62053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item173689137841050749 : Certify.Good 14 173689137841050749 :=
  ⟨12, by decide, by decide, by decide, success [7, 47, 5503063, 95933939] ⟨pr7, pr47, pr5503063, pr95933939, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr6317 : Nat.Prime 6317 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr33161 : Nat.Prime 33161 := 
  lucas 3 [2, 2, 2, 5, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item173786437768112849 : Certify.Good 14 173786437768112849 :=
  ⟨4, by decide, by decide, by decide, success [23, 41, 929, 947, 6317, 33161] ⟨pr23, pr41, pr929, pr947, pr6317, pr33161, trivial⟩ (by decide +kernel)⟩
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2605103 : Nat.Prime 2605103 := 
  lucas 5 [2, 113, 11527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr11527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12289 : Nat.Prime 12289 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49157 : Nat.Prime 49157 := 
  lucas 2 [2, 2, 12289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr151895131 : Nat.Prime 151895131 := 
  lucas 3 [2, 3, 5, 103, 49157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr103, pr49157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3341692883 : Nat.Prime 3341692883 := 
  lucas 2 [2, 11, 151895131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr151895131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66833857661 : Nat.Prime 66833857661 := 
  lucas 2 [2, 2, 5, 3341692883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3341692883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item174109083094245107 : Certify.Good 14 174109083094245107 :=
  ⟨10, by decide, by decide, by decide, success [2605103, 66833857661] ⟨pr2605103, pr66833857661, trivial⟩ (by decide +kernel)⟩
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1874261 : Nat.Prime 1874261 := 
  lucas 2 [2, 2, 5, 31, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr38892643 : Nat.Prime 38892643 := 
  lucas 2 [2, 3, 2543, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2543, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item174146068904795149 : Certify.Good 14 174146068904795149 :=
  ⟨1, by decide, by decide, by decide, success [2389, 1874261, 38892643] ⟨pr2389, pr1874261, pr38892643, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr328637 : Nat.Prime 328637 := 
  lucas 3 [2, 2, 7, 11, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr28800007 : Nat.Prime 28800007 := 
  lucas 3 [2, 3, 17, 17, 17, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr17, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item174312262082754427 : Certify.Good 14 174312262082754427 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 877, 328637, 28800007] ⟨pr3, pr7, pr877, pr328637, pr28800007, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr16421 : Nat.Prime 16421 := 
  lucas 2 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32843 : Nat.Prime 32843 := 
  lucas 2 [2, 16421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65687 : Nat.Prime 65687 := 
  lucas 5 [2, 32843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr394123 : Nat.Prime 394123 := 
  lucas 2 [2, 3, 65687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr65687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1576493 : Nat.Prime 1576493 := 
  lucas 2 [2, 2, 394123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr394123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr355063 : Nat.Prime 355063 := 
  lucas 7 [2, 3, 17, 59, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr59, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161209248208993 : Nat.Prime 161209248208993 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 355063, 1576493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr355063, pr1576493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item177168963781683371 : Certify.Good 14 177168963781683371 :=
  ⟨6, by decide, by decide, by decide, success [7, 157, 161209248208993] ⟨pr7, pr157, pr161209248208993, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr38977 : Nat.Prime 38977 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr279311 : Nat.Prime 279311 := 
  lucas 7 [2, 5, 17, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item177769972363394639 : Certify.Good 14 177769972363394639 :=
  ⟨8, by decide, by decide, by decide, success [7, 1373, 1699, 38977, 279311] ⟨pr7, pr1373, pr1699, pr38977, pr279311, trivial⟩ (by decide +kernel)⟩
theorem pr37831 : Nat.Prime 37831 := 
  lucas 3 [2, 3, 5, 13, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40699 : Nat.Prime 40699 := 
  lucas 2 [2, 3, 3, 7, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr16501399 : Nat.Prime 16501399 := 
  lucas 3 [2, 3, 1039, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1039, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item177848564993629121 : Certify.Good 14 177848564993629121 :=
  ⟨2, by decide, by decide, by decide, success [7, 37831, 40699, 16501399] ⟨pr7, pr37831, pr40699, pr16501399, trivial⟩ (by decide +kernel)⟩
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr6949 : Nat.Prime 6949 := by norm_num
theorem pr155821 : Nat.Prime 155821 := 
  lucas 6 [2, 2, 3, 5, 7, 7, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1869853 : Nat.Prime 1869853 := 
  lucas 2 [2, 2, 3, 155821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr155821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2182926227497 : Nat.Prime 2182926227497 := 
  lucas 10 [2, 2, 2, 3, 7, 6949, 1869853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr6949, pr1869853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item177910670467234021 : Certify.Good 14 177910670467234021 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 3881, 2182926227497] ⟨pr3, pr7, pr3881, pr2182926227497, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr221461 : Nat.Prime 221461 := 
  lucas 2 [2, 2, 3, 5, 3691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr3691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8858441 : Nat.Prime 8858441 := 
  lucas 3 [2, 2, 2, 5, 221461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr221461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr5131303576244149 : Nat.Prime 5131303576244149 := 
  lucas 2 [2, 2, 3, 23, 1259, 1667, 8858441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr1259, pr1667, pr8858441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item179595625168545727 : Certify.Good 14 179595625168545727 :=
  ⟨9, by decide, by decide, by decide, success [5, 7, 5131303576244149] ⟨pr5, pr7, pr5131303576244149, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr565813 : Nat.Prime 565813 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr1084301 : Nat.Prime 1084301 := 
  lucas 10 [2, 2, 5, 5, 7, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19632371254817 : Nat.Prime 19632371254817 := 
  lucas 3 [2, 2, 2, 2, 2, 565813, 1084301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr565813, pr1084301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item179616564610320737 : Certify.Good 14 179616564610320737 :=
  ⟨2, by decide, by decide, by decide, success [7, 1307, 19632371254817] ⟨pr7, pr1307, pr19632371254817, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr2388173 : Nat.Prime 2388173 := 
  lucas 2 [2, 2, 149, 4007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr149, pr4007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr68399 : Nat.Prime 68399 := 
  lucas 7 [2, 11, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249929947 : Nat.Prime 249929947 := 
  lucas 2 [2, 3, 3, 7, 29, 68399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr29, pr68399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item179659661346366133 : Certify.Good 14 179659661346366133 :=
  ⟨1, by decide, by decide, by decide, success [7, 43, 2388173, 249929947] ⟨pr7, pr43, pr2388173, pr249929947, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr4283 : Nat.Prime 4283 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr15820501 : Nat.Prime 15820501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 53, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr53, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr158205011 : Nat.Prime 158205011 := 
  lucas 6 [2, 5, 15820501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15820501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item180446154101002721 : Certify.Good 14 180446154101002721 :=
  ⟨8, by decide, by decide, by decide, success [5, 13, 17, 241, 4283, 158205011] ⟨pr5, pr13, pr17, pr241, pr4283, pr158205011, trivial⟩ (by decide +kernel)⟩
theorem pr3389 : Nat.Prime 3389 := by norm_num
theorem pr3931241 : Nat.Prime 3931241 := 
  lucas 6 [2, 2, 2, 5, 29, 3389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr29, pr3389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292021 : Nat.Prime 292021 := 
  lucas 2 [2, 2, 3, 5, 31, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6424463 : Nat.Prime 6424463 := 
  lucas 5 [2, 11, 292021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr292021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2197166347 : Nat.Prime 2197166347 := 
  lucas 5 [2, 3, 3, 19, 6424463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr6424463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item181389398970079183 : Certify.Good 14 181389398970079183 :=
  ⟨4, by decide, by decide, by decide, success [3, 7, 3931241, 2197166347] ⟨pr3, pr7, pr3931241, pr2197166347, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr106273 : Nat.Prime 106273 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92457511 : Nat.Prime 92457511 := 
  lucas 3 [2, 3, 5, 29, 106273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr106273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37722664489 : Nat.Prime 37722664489 := 
  lucas 7 [2, 2, 2, 3, 17, 92457511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr92457511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr72578406476837 : Nat.Prime 72578406476837 := 
  lucas 2 [2, 2, 13, 37, 37722664489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr37722664489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item181518594598585721 : Certify.Good 14 181518594598585721 :=
  ⟨14, by decide, by decide, by decide, success [41, 61, 72578406476837] ⟨pr41, pr61, pr72578406476837, trivial⟩ (by decide +kernel)⟩
theorem pr19553 : Nat.Prime 19553 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39107 : Nat.Prime 39107 := 
  lucas 2 [2, 19553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61153 : Nat.Prime 61153 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr978449 : Nat.Prime 978449 := 
  lucas 3 [2, 2, 2, 2, 61153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr61153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1581889 : Nat.Prime 1581889 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 3, 7, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item181589175153798689 : Certify.Good 14 181589175153798689 :=
  ⟨3, by decide, by decide, by decide, success [3, 39107, 978449, 1581889] ⟨pr3, pr39107, pr978449, pr1581889, trivial⟩ (by decide +kernel)⟩
theorem pr3709 : Nat.Prime 3709 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17623 : Nat.Prime 17623 := 
  lucas 3 [2, 3, 3, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15402503 : Nat.Prime 15402503 := 
  lucas 5 [2, 19, 23, 17623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr23, pr17623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73192694257 : Nat.Prime 73192694257 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 11, 15402503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr15402503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1171083108113 : Nat.Prime 1171083108113 := 
  lucas 3 [2, 2, 2, 2, 73192694257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr73192694257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16395163513583 : Nat.Prime 16395163513583 := 
  lucas 10 [2, 7, 1171083108113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1171083108113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item182428984415640089 : Certify.Good 14 182428984415640089 :=
  ⟨11, by decide, by decide, by decide, success [3, 3709, 16395163513583] ⟨pr3, pr3709, pr16395163513583, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [170734589958601237, 172174849281420941, 172630097592494341, 172693110946572857, 173341618719343391, 173689137841050749, 173786437768112849, 174109083094245107, 174146068904795149, 174312262082754427, 177168963781683371, 177769972363394639, 177848564993629121, 177910670467234021, 179595625168545727, 179616564610320737, 179659661346366133, 180446154101002721, 181389398970079183, 181518594598585721, 181589175153798689, 182428984415640089]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item170734589958601237 (
  cons item172174849281420941 (
  cons item172630097592494341 (
  cons item172693110946572857 (
  cons item173341618719343391 (
  cons item173689137841050749 (
  cons item173786437768112849 (
  cons item174109083094245107 (
  cons item174146068904795149 (
  cons item174312262082754427 (
  cons item177168963781683371 (
  cons item177769972363394639 (
  cons item177848564993629121 (
  cons item177910670467234021 (
  cons item179595625168545727 (
  cons item179616564610320737 (
  cons item179659661346366133 (
  cons item180446154101002721 (
  cons item181389398970079183 (
  cons item181518594598585721 (
  cons item181589175153798689 (
  cons item182428984415640089 (nil))))))))))))))))))))))
end Sieve.Rem14b13
