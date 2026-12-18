import Extra
namespace Sieve.Check15b111
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr434011 : Nat.Prime 434011 := 
  lucas 7 [2, 3, 5, 17, 23, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr23, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr35933 : Nat.Prime 35933 := 
  lucas 2 [2, 2, 13, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366565156300342187 : Nat.Prime 366565156300342187 := 
  lucas 2 [2, 11, 379, 2819, 35933, 434011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr379, pr2819, pr35933, pr434011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1832825781501711959 : Extra.Classified 1832825781501711959 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 366565156300342187] ⟨pr5, pr366565156300342187, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr3217 : Nat.Prime 3217 := by norm_num
theorem pr463249 : Nat.Prime 463249 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16381 : Nat.Prime 16381 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr160894183 : Nat.Prime 160894183 := 
  lucas 3 [2, 3, 1637, 16381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1637, pr16381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1832867300137523609 : Extra.Classified 1832867300137523609 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 1171, 463249, 160894183] ⟨pr3, pr7, pr1171, pr463249, pr160894183, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5099 : Nat.Prime 5099 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr11596486725451 : Nat.Prime 11596486725451 := 
  lucas 3 [2, 3, 3, 3, 5, 5, 11, 31, 71, 197, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr11, pr31, pr71, pr197, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1833045060205314631 : Extra.Classified 1833045060205314631 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 5099, 11596486725451] ⟨pr31, pr5099, pr11596486725451, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr3719 : Nat.Prime 3719 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr67083323 : Nat.Prime 67083323 := 
  lucas 2 [2, 29, 311, 3719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr311, pr3719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134166647 : Nat.Prime 134166647 := 
  lucas 5 [2, 67083323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67083323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr126757 : Nat.Prime 126757 := 
  lucas 2 [2, 2, 3, 3, 7, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr471282527 : Nat.Prime 471282527 := 
  lucas 5 [2, 11, 13, 13, 126757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr13, pr126757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1833681496681034149 : Extra.Classified 1833681496681034149 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [29, 134166647, 471282527] ⟨pr29, pr134166647, pr471282527, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr10513 : Nat.Prime 10513 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr826499 : Nat.Prime 826499 := 
  lucas 2 [2, 79, 5231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr5231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr35597311931 : Nat.Prime 35597311931 := 
  lucas 2 [2, 5, 59, 73, 826499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59, pr73, pr826499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4983623670341 : Nat.Prime 4983623670341 := 
  lucas 2 [2, 2, 5, 7, 35597311931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr35597311931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1833749247620339039 : Extra.Classified 1833749247620339039 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 10513, 4983623670341] ⟨pr5, pr7, pr10513, pr4983623670341, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr109841 : Nat.Prime 109841 := 
  lucas 3 [2, 2, 2, 2, 5, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11796341 : Nat.Prime 11796341 := 
  lucas 2 [2, 2, 5, 19, 37, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr37, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr575732218847 : Nat.Prime 575732218847 := 
  lucas 5 [2, 23, 1061, 11796341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1061, pr11796341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1833931076860826491 : Extra.Classified 1833931076860826491 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [29, 109841, 575732218847] ⟨pr29, pr109841, pr575732218847, trivial⟩ (by decide +kernel)⟩
theorem pr4079 : Nat.Prime 4079 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr75337 : Nat.Prime 75337 := 
  lucas 5 [2, 2, 2, 3, 43, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr43, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32997607 : Nat.Prime 32997607 := 
  lucas 5 [2, 3, 73, 75337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr75337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31875688363 : Nat.Prime 31875688363 := 
  lucas 2 [2, 3, 7, 23, 32997607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr32997607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1833945257604909089 : Extra.Classified 1833945257604909089 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 13, 31, 4079, 31875688363] ⟨pr5, pr7, pr13, pr31, pr4079, pr31875688363, trivial⟩ (by decide +kernel)⟩
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr16703 : Nat.Prime 16703 := 
  lucas 5 [2, 7, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr22469 : Nat.Prime 22469 := 
  lucas 2 [2, 2, 41, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15503611 : Nat.Prime 15503611 := 
  lucas 3 [2, 3, 5, 23, 22469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr22469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3534823309 : Nat.Prime 3534823309 := 
  lucas 2 [2, 2, 3, 19, 15503611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr15503611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1836270023163789991 : Extra.Classified 1836270023163789991 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 1481, 16703, 3534823309] ⟨pr3, pr7, pr1481, pr16703, pr3534823309, trivial⟩ (by decide +kernel)⟩
theorem pr6421 : Nat.Prime 6421 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr218681 : Nat.Prime 218681 := 
  lucas 13 [2, 2, 2, 5, 7, 11, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr437363 : Nat.Prime 437363 := 
  lucas 2 [2, 218681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr218681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr25998204672767 : Nat.Prime 25998204672767 := 
  lucas 5 [2, 269, 313, 353, 437363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr269, pr313, pr353, pr437363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1836279194242205981 : Extra.Classified 1836279194242205981 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 6421, 25998204672767] ⟨pr11, pr6421, pr25998204672767, trivial⟩ (by decide +kernel)⟩
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr29311 : Nat.Prime 29311 := 
  lucas 3 [2, 3, 5, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr527599 : Nat.Prime 527599 := 
  lucas 3 [2, 3, 3, 29311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6331189 : Nat.Prime 6331189 := 
  lucas 6 [2, 2, 3, 527599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr527599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13441 : Nat.Prime 13441 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr154183 : Nat.Prime 154183 := 
  lucas 3 [2, 3, 7, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8289494813 : Nat.Prime 8289494813 := 
  lucas 2 [2, 2, 13441, 154183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13441, pr154183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1836882543146793059 : Extra.Classified 1836882543146793059 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 6331189, 8289494813] ⟨pr5, pr7, pr6331189, pr8289494813, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr6101 : Nat.Prime 6101 := by norm_num
theorem pr12203 : Nat.Prime 12203 := 
  lucas 2 [2, 6101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr99347 : Nat.Prime 99347 := 
  lucas 2 [2, 13, 3821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr4344679 : Nat.Prime 4344679 := 
  lucas 3 [2, 3, 3, 3, 3, 13, 2063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr13, pr2063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1838249642510605307 : Extra.Classified 1838249642510605307 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [349, 12203, 99347, 4344679] ⟨pr349, pr12203, pr99347, pr4344679, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr11059 : Nat.Prime 11059 := 
  lucas 10 [2, 3, 19, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10727231 : Nat.Prime 10727231 := 
  lucas 11 [2, 5, 97, 11059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr97, pr11059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr14009 : Nat.Prime 14009 := 
  lucas 3 [2, 2, 2, 17, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8162399887 : Nat.Prime 8162399887 := 
  lucas 6 [2, 3, 19, 19, 269, 14009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr19, pr269, pr14009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1838758931146680853 : Extra.Classified 1838758931146680853 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 10727231, 8162399887] ⟨pr3, pr7, pr10727231, pr8162399887, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr6277 : Nat.Prime 6277 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr537787 : Nat.Prime 537787 := 
  lucas 3 [2, 3, 3, 3, 23, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92318342744653 : Nat.Prime 92318342744653 := 
  lucas 6 [2, 2, 3, 43, 53, 6277, 537787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr53, pr6277, pr537787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1840181525929169273 : Extra.Classified 1840181525929169273 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 643, 92318342744653] ⟨pr31, pr643, pr92318342744653, trivial⟩ (by decide +kernel)⟩
theorem pr82223 : Nat.Prime 82223 := 
  lucas 5 [2, 7, 7, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27133591 : Nat.Prime 27133591 := 
  lucas 3 [2, 3, 5, 11, 82223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr82223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193663 : Nat.Prime 193663 := 
  lucas 5 [2, 3, 3, 7, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1936631 : Nat.Prime 1936631 := 
  lucas 7 [2, 5, 193663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr193663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67871170027 : Nat.Prime 67871170027 := 
  lucas 2 [2, 3, 3, 3, 11, 59, 1936631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr59, pr1936631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1841588568204076973 : Extra.Classified 1841588568204076973 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [27133591, 67871170027] ⟨pr27133591, pr67871170027, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr11261 : Nat.Prime 11261 := 
  lucas 2 [2, 2, 5, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67567 : Nat.Prime 67567 := 
  lucas 3 [2, 3, 11261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr111886087177 : Nat.Prime 111886087177 := 
  lucas 10 [2, 2, 2, 3, 3, 109, 211, 67567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr109, pr211, pr67567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1841740433765784029 : Extra.Classified 1841740433765784029 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 71, 109, 709, 111886087177] ⟨pr3, pr71, pr109, pr709, pr111886087177, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr8443 : Nat.Prime 8443 := by norm_num
theorem pr84431 : Nat.Prime 84431 := 
  lucas 7 [2, 5, 8443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr8443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr800574743 : Nat.Prime 800574743 := 
  lucas 5 [2, 11, 431, 84431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr431, pr84431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16648752355429 : Nat.Prime 16648752355429 := 
  lucas 2 [2, 2, 3, 1733, 800574743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1733, pr800574743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366272551819439 : Nat.Prime 366272551819439 := 
  lucas 11 [2, 11, 16648752355429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr16648752355429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1843449753307236491 : Extra.Classified 1843449753307236491 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 719, 366272551819439] ⟨pr7, pr719, pr366272551819439, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr116849 : Nat.Prime 116849 := 
  lucas 3 [2, 2, 2, 2, 67, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr67, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2963 : Nat.Prime 2963 := by norm_num
theorem pr5638271887710221 : Nat.Prime 5638271887710221 := 
  lucas 2 [2, 2, 5, 11, 79, 937, 2963, 116849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr79, pr937, pr2963, pr116849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1843714907281242283 : Extra.Classified 1843714907281242283 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 109, 5638271887710221] ⟨pr3, pr109, pr5638271887710221, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr38609 : Nat.Prime 38609 := 
  lucas 3 [2, 2, 2, 2, 19, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr93419 : Nat.Prime 93419 := 
  lucas 2 [2, 13, 3593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr20389 : Nat.Prime 20389 := 
  lucas 6 [2, 2, 3, 1699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr73033399 : Nat.Prime 73033399 := 
  lucas 15 [2, 3, 3, 199, 20389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr199, pr20389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1843925289286496987 : Extra.Classified 1843925289286496987 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 38609, 93419, 73033399] ⟨pr7, pr38609, pr93419, pr73033399, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr568033 : Nat.Prime 568033 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 61, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr61, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3251 : Nat.Prime 3251 := by norm_num
theorem pr3106107826007 : Nat.Prime 3106107826007 := 
  lucas 5 [2, 29, 29, 3251, 568033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr29, pr3251, pr568033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18636646956043 : Nat.Prime 18636646956043 := 
  lucas 2 [2, 3, 3106107826007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3106107826007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr186366469560431 : Nat.Prime 186366469560431 := 
  lucas 31 [2, 5, 18636646956043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr18636646956043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr615009349549422301 : Nat.Prime 615009349549422301 := 
  lucas 6 [2, 2, 3, 5, 5, 11, 186366469560431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr186366469560431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1845028048648266967 : Extra.Classified 1845028048648266967 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 615009349549422301] ⟨pr3, pr615009349549422301, trivial⟩ (by decide +kernel)⟩
theorem pr3700901 : Nat.Prime 3700901 := 
  lucas 2 [2, 2, 5, 5, 7, 17, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr17, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr2801 : Nat.Prime 2801 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr166299033709 : Nat.Prime 166299033709 := 
  lucas 2 [2, 2, 3, 3, 647, 2549, 2801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr647, pr2549, pr2801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1846368780458015459 : Extra.Classified 1846368780458015459 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 3700901, 166299033709] ⟨pr3, pr3700901, pr166299033709, trivial⟩ (by decide +kernel)⟩
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr4463 : Nat.Prime 4463 := by norm_num
theorem pr2329687 : Nat.Prime 2329687 := 
  lucas 3 [2, 3, 3, 29, 4463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr4463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89539190159 : Nat.Prime 89539190159 := 
  lucas 11 [2, 11, 1747, 2329687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1747, pr2329687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1240117783702151 : Nat.Prime 1240117783702151 := 
  lucas 7 [2, 5, 5, 277, 89539190159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr277, pr89539190159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1846535379932502967 : Extra.Classified 1846535379932502967 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1489, 1240117783702151] ⟨pr1489, pr1240117783702151, trivial⟩ (by decide +kernel)⟩
theorem pr7079 : Nat.Prime 7079 := by norm_num
theorem pr276047 : Nat.Prime 276047 := 
  lucas 5 [2, 17, 23, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr23, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr4999 : Nat.Prime 4999 := by norm_num
theorem pr89983 : Nat.Prime 89983 := 
  lucas 3 [2, 3, 3, 4999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31299356924566463 : Nat.Prime 31299356924566463 := 
  lucas 5 [2, 89, 7079, 89983, 276047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr7079, pr89983, pr276047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1846662058549421381 : Extra.Classified 1846662058549421381 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [59, 31299356924566463] ⟨pr59, pr31299356924566463, trivial⟩ (by decide +kernel)⟩
theorem pr104959 : Nat.Prime 104959 := 
  lucas 3 [2, 3, 3, 7, 7, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr7, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr48259 : Nat.Prime 48259 := 
  lucas 2 [2, 3, 3, 7, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1158217 : Nat.Prime 1158217 := 
  lucas 5 [2, 2, 2, 3, 48259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr48259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr26561 : Nat.Prime 26561 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15192893 : Nat.Prime 15192893 := 
  lucas 2 [2, 2, 11, 13, 26561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr26561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1846928566591982491 : Extra.Classified 1846928566591982491 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [104959, 1158217, 15192893] ⟨pr104959, pr1158217, pr15192893, trivial⟩ (by decide +kernel)⟩
theorem pr8053 : Nat.Prime 8053 := by norm_num
theorem pr5651 : Nat.Prime 5651 := by norm_num
theorem pr237343 : Nat.Prime 237343 := 
  lucas 3 [2, 3, 7, 5651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8971 : Nat.Prime 8971 := by norm_num
theorem pr322292147 : Nat.Prime 322292147 := 
  lucas 5 [2, 11, 23, 71, 8971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr71, pr8971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1848013352912327987 : Extra.Classified 1848013352912327987 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 8053, 237343, 322292147] ⟨pr3, pr8053, pr237343, pr322292147, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1832825781501711959, 1832867300137523609, 1833045060205314631, 1833681496681034149, 1833749247620339039, 1833931076860826491, 1833945257604909089, 1836270023163789991, 1836279194242205981, 1836882543146793059, 1838249642510605307, 1838758931146680853, 1840181525929169273, 1841588568204076973, 1841740433765784029, 1843449753307236491, 1843714907281242283, 1843925289286496987, 1845028048648266967, 1846368780458015459, 1846535379932502967, 1846662058549421381, 1846928566591982491, 1848013352912327987]
theorem checked : Safe Extra.Classified entries :=
  cons item1832825781501711959 (
  cons item1832867300137523609 (
  cons item1833045060205314631 (
  cons item1833681496681034149 (
  cons item1833749247620339039 (
  cons item1833931076860826491 (
  cons item1833945257604909089 (
  cons item1836270023163789991 (
  cons item1836279194242205981 (
  cons item1836882543146793059 (
  cons item1838249642510605307 (
  cons item1838758931146680853 (
  cons item1840181525929169273 (
  cons item1841588568204076973 (
  cons item1841740433765784029 (
  cons item1843449753307236491 (
  cons item1843714907281242283 (
  cons item1843925289286496987 (
  cons item1845028048648266967 (
  cons item1846368780458015459 (
  cons item1846535379932502967 (
  cons item1846662058549421381 (
  cons item1846928566591982491 (
  cons item1848013352912327987 (nil))))))))))))))))))))))))
end Sieve.Check15b111
