import Extra
namespace Sieve.Check15b113
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr9059 : Nat.Prime 9059 := by norm_num
theorem pr108709 : Nat.Prime 108709 := 
  lucas 6 [2, 2, 3, 9059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr14321 : Nat.Prime 14321 := 
  lucas 3 [2, 2, 2, 2, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28643 : Nat.Prime 28643 := 
  lucas 2 [2, 14321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr687433 : Nat.Prime 687433 := 
  lucas 10 [2, 2, 2, 3, 28643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr28643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr78018280772869 : Nat.Prime 78018280772869 := 
  lucas 2 [2, 2, 3, 3, 29, 108709, 687433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr108709, pr687433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1716402177003119 : Nat.Prime 1716402177003119 := 
  lucas 7 [2, 11, 78018280772869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr78018280772869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1862296362048384371 : Extra.Classified 1862296362048384371 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 31, 1716402177003119] ⟨pr5, pr7, pr31, pr1716402177003119, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr403241 : Nat.Prime 403241 := 
  lucas 7 [2, 2, 2, 5, 17, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr806483 : Nat.Prime 806483 := 
  lucas 2 [2, 403241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr403241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr18443 : Nat.Prime 18443 := 
  lucas 2 [2, 9221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24898051 : Nat.Prime 24898051 := 
  lucas 3 [2, 3, 3, 3, 5, 5, 18443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr18443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12349433297 : Nat.Prime 12349433297 := 
  lucas 3 [2, 2, 2, 2, 31, 24898051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr24898051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1862446698555256433 : Extra.Classified 1862446698555256433 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 17, 806483, 12349433297] ⟨pr11, pr17, pr806483, pr12349433297, trivial⟩ (by decide +kernel)⟩
theorem pr2309 : Nat.Prime 2309 := by norm_num
theorem pr7963 : Nat.Prime 7963 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4491133 : Nat.Prime 4491133 := 
  lucas 5 [2, 2, 3, 47, 7963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr7963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8741 : Nat.Prime 8741 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr115258533071609 : Nat.Prime 115258533071609 := 
  lucas 3 [2, 2, 2, 367, 8741, 4491133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr367, pr8741, pr4491133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1862923670036416523 : Extra.Classified 1862923670036416523 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 2309, 115258533071609] ⟨pr7, pr2309, pr115258533071609, trivial⟩ (by decide +kernel)⟩
theorem pr26113 : Nat.Prime 26113 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr22826407 : Nat.Prime 22826407 := 
  lucas 3 [2, 3, 811, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr811, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr6491556233917 : Nat.Prime 6491556233917 := 
  lucas 2 [2, 2, 3, 13, 1823, 22826407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1823, pr22826407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1864654087299029023 : Extra.Classified 1864654087299029023 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [11, 26113, 6491556233917] ⟨pr11, pr26113, pr6491556233917, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr41221 : Nat.Prime 41221 := 
  lucas 2 [2, 2, 3, 3, 5, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr219463 : Nat.Prime 219463 := 
  lucas 3 [2, 3, 79, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7703 : Nat.Prime 7703 := by norm_num
theorem pr46219 : Nat.Prime 46219 := 
  lucas 3 [2, 3, 7703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr41227349 : Nat.Prime 41227349 := 
  lucas 2 [2, 2, 223, 46219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr223, pr46219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1864812832036749659 : Extra.Classified 1864812832036749659 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 41221, 219463, 41227349] ⟨pr5, pr41221, pr219463, pr41227349, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr65587 : Nat.Prime 65587 := 
  lucas 2 [2, 3, 17, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38040461 : Nat.Prime 38040461 := 
  lucas 2 [2, 2, 5, 29, 65587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29, pr65587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr36373 : Nat.Prime 36373 := 
  lucas 2 [2, 2, 3, 7, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20950849 : Nat.Prime 20950849 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 3, 36373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr36373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr209508491 : Nat.Prime 209508491 := 
  lucas 6 [2, 5, 20950849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr20950849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16341662299 : Nat.Prime 16341662299 := 
  lucas 10 [2, 3, 13, 209508491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr209508491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1864933102080839533 : Extra.Classified 1864933102080839533 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 38040461, 16341662299] ⟨pr3, pr38040461, pr16341662299, trivial⟩ (by decide +kernel)⟩
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr79841 : Nat.Prime 79841 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr159683 : Nat.Prime 159683 := 
  lucas 2 [2, 79841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr416745929 : Nat.Prime 416745929 := 
  lucas 3 [2, 2, 2, 127, 173, 2371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr127, pr173, pr2371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1668650699717 : Nat.Prime 1668650699717 := 
  lucas 3 [2, 2, 7, 11, 13, 416745929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr13, pr416745929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1865186047780368041 : Extra.Classified 1865186047780368041 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 159683, 1668650699717] ⟨pr7, pr159683, pr1668650699717, trivial⟩ (by decide +kernel)⟩
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr14683 : Nat.Prime 14683 := 
  lucas 3 [2, 3, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr11897 : Nat.Prime 11897 := 
  lucas 3 [2, 2, 2, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95177 : Nat.Prime 95177 := 
  lucas 3 [2, 2, 2, 11897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr761417 : Nat.Prime 761417 := 
  lucas 3 [2, 2, 2, 95177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr95177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr7945381 : Nat.Prime 7945381 := 
  lucas 13 [2, 2, 3, 3, 5, 37, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr37, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1865397498402670859 : Extra.Classified 1865397498402670859 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 14683, 761417, 7945381] ⟨pr3, pr7, pr14683, pr761417, pr7945381, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr2473 : Nat.Prime 2473 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr33533 : Nat.Prime 33533 := 
  lucas 2 [2, 2, 83, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr83, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8458565119 : Nat.Prime 8458565119 := 
  lucas 3 [2, 3, 17, 2473, 33533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr2473, pr33533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr621828877153749301 : Nat.Prime 621828877153749301 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 7, 7, 1667, 8458565119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr7, pr1667, pr8458565119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1865486631461251999 : Extra.Classified 1865486631461251999 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 621828877153749301] ⟨pr3, pr621828877153749301, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr52517 : Nat.Prime 52517 := 
  lucas 2 [2, 2, 19, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr315103 : Nat.Prime 315103 := 
  lucas 5 [2, 3, 52517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr52517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr1580309 : Nat.Prime 1580309 := 
  lucas 2 [2, 2, 461, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr461, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31606181 : Nat.Prime 31606181 := 
  lucas 3 [2, 2, 5, 1580309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1580309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1184346814433 : Nat.Prime 1184346814433 := 
  lucas 3 [2, 2, 2, 2, 2, 1171, 31606181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1171, pr31606181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1865956171341408059 : Extra.Classified 1865956171341408059 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 315103, 1184346814433] ⟨pr5, pr315103, pr1184346814433, trivial⟩ (by decide +kernel)⟩
theorem pr6581 : Nat.Prime 6581 := by norm_num
theorem pr13163 : Nat.Prime 13163 := 
  lucas 2 [2, 6581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr327758701 : Nat.Prime 327758701 := 
  lucas 2 [2, 2, 3, 5, 5, 83, 13163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr83, pr13163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28211 : Nat.Prime 28211 := 
  lucas 2 [2, 5, 7, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1719830532787447 : Nat.Prime 1719830532787447 := 
  lucas 3 [2, 3, 31, 28211, 327758701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr28211, pr327758701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1866016128074380123 : Extra.Classified 1866016128074380123 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 31, 1719830532787447] ⟨pr5, pr7, pr31, pr1719830532787447, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1546903271 : Nat.Prime 1546903271 := 
  lucas 7 [2, 5, 11, 17, 61, 71, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr17, pr61, pr71, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr29163343516666747 : Nat.Prime 29163343516666747 := 
  lucas 2 [2, 3, 29, 97, 1117, 1546903271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr97, pr1117, pr1546903271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1866453985066671809 : Nat.Prime 1866453985066671809 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 29163343516666747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr29163343516666747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1866453985066673857 : Extra.Classified 1866453985066673857 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1866453985066671809] ⟨pr1866453985066671809, trivial⟩ (by decide +kernel)⟩
theorem pr8839 : Nat.Prime 8839 := by norm_num
theorem pr10957 : Nat.Prime 10957 := 
  lucas 5 [2, 2, 3, 11, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38656297 : Nat.Prime 38656297 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 7, 10957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr10957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr346746984091 : Nat.Prime 346746984091 := 
  lucas 3 [2, 3, 5, 13, 23, 38656297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr23, pr38656297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1866522024759634589 : Extra.Classified 1866522024759634589 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 29, 8839, 346746984091] ⟨pr3, pr7, pr29, pr8839, pr346746984091, trivial⟩ (by decide +kernel)⟩
theorem pr26731 : Nat.Prime 26731 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr17807 : Nat.Prime 17807 := 
  lucas 5 [2, 29, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4594207 : Nat.Prime 4594207 := 
  lucas 3 [2, 3, 43, 17807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr17807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4659150710153 : Nat.Prime 4659150710153 := 
  lucas 3 [2, 2, 2, 109, 1163, 4594207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr109, pr1163, pr4594207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1868156364496501741 : Extra.Classified 1868156364496501741 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 26731, 4659150710153] ⟨pr3, pr5, pr26731, pr4659150710153, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr79549 : Nat.Prime 79549 := 
  lucas 2 [2, 2, 3, 7, 947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16663237057543 : Nat.Prime 16663237057543 := 
  lucas 3 [2, 3, 59, 131, 4517, 79549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr131, pr4517, pr79549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr266945057661838861 : Nat.Prime 266945057661838861 := 
  lucas 2 [2, 2, 3, 3, 5, 89, 16663237057543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr89, pr16663237057543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1868615403632872283 : Extra.Classified 1868615403632872283 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 266945057661838861] ⟨pr7, pr266945057661838861, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr17581 : Nat.Prime 17581 := 
  lucas 10 [2, 2, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr144726793 : Nat.Prime 144726793 := 
  lucas 10 [2, 2, 2, 3, 7, 7, 7, 17581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr7, pr17581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr36761 : Nat.Prime 36761 := 
  lucas 6 [2, 2, 2, 5, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12921491501 : Nat.Prime 12921491501 := 
  lucas 11 [2, 2, 5, 5, 5, 19, 37, 36761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr19, pr37, pr36761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1870086025716486421 : Extra.Classified 1870086025716486421 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [144726793, 12921491501] ⟨pr144726793, pr12921491501, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr22129 : Nat.Prime 22129 := 
  lucas 19 [2, 2, 2, 2, 3, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2921029 : Nat.Prime 2921029 := 
  lucas 6 [2, 2, 3, 11, 22129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr22129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr730257251 : Nat.Prime 730257251 := 
  lucas 2 [2, 5, 5, 5, 2921029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr2921029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr15928371158813 : Nat.Prime 15928371158813 := 
  lucas 3 [2, 2, 7, 19, 41, 730257251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr41, pr730257251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1870229699612028427 : Extra.Classified 1870229699612028427 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 23, 1021, 15928371158813] ⟨pr5, pr23, pr1021, pr15928371158813, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr7237 : Nat.Prime 7237 := by norm_num
theorem pr115793 : Nat.Prime 115793 := 
  lucas 3 [2, 2, 2, 2, 7237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1685019737 : Nat.Prime 1685019737 := 
  lucas 3 [2, 2, 2, 17, 107, 115793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr107, pr115793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1871152656910079771 : Extra.Classified 1871152656910079771 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 43, 827, 1487, 1685019737] ⟨pr3, pr7, pr43, pr827, pr1487, pr1685019737, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr145771 : Nat.Prime 145771 := 
  lucas 2 [2, 3, 5, 43, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr43, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273913 : Nat.Prime 273913 := 
  lucas 5 [2, 2, 2, 3, 101, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr101, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32869561 : Nat.Prime 32869561 := 
  lucas 17 [2, 2, 2, 3, 5, 273913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr273913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31160343829 : Nat.Prime 31160343829 := 
  lucas 6 [2, 2, 3, 79, 32869561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr32869561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1871417085882429509 : Nat.Prime 1871417085882429509 := 
  lucas 2 [2, 2, 103, 145771, 31160343829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr103, pr145771, pr31160343829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1871417085882431557 : Extra.Classified 1871417085882431557 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1871417085882429509] ⟨pr1871417085882429509, trivial⟩ (by decide +kernel)⟩
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr76207 : Nat.Prime 76207 := 
  lucas 3 [2, 3, 13, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3877 : Nat.Prime 3877 := by norm_num
theorem pr3295451 : Nat.Prime 3295451 := 
  lucas 6 [2, 5, 5, 17, 3877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr3877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130088672996927 : Nat.Prime 130088672996927 := 
  lucas 5 [2, 7, 37, 76207, 3295451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr37, pr76207, pr3295451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623905275693261893 : Nat.Prime 623905275693261893 := 
  lucas 2 [2, 2, 11, 109, 130088672996927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr109, pr130088672996927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1871715827079786703 : Extra.Classified 1871715827079786703 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 623905275693261893] ⟨pr3, pr623905275693261893, trivial⟩ (by decide +kernel)⟩
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr30253 : Nat.Prime 30253 := 
  lucas 2 [2, 2, 3, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42979 : Nat.Prime 42979 := 
  lucas 3 [2, 3, 13, 19, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4297901 : Nat.Prime 4297901 := 
  lucas 2 [2, 2, 5, 5, 42979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr42979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85958021 : Nat.Prime 85958021 := 
  lucas 3 [2, 2, 5, 4297901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr4297901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77534134943 : Nat.Prime 77534134943 := 
  lucas 5 [2, 11, 41, 85958021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr41, pr85958021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155068269887 : Nat.Prime 155068269887 := 
  lucas 5 [2, 77534134943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr77534134943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1871820867187673021 : Extra.Classified 1871820867187673021 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 19, 30253, 155068269887] ⟨pr3, pr7, pr19, pr30253, pr155068269887, trivial⟩ (by decide +kernel)⟩
theorem pr2467 : Nat.Prime 2467 := by norm_num
theorem pr59209 : Nat.Prime 59209 := 
  lucas 11 [2, 2, 2, 3, 2467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6073 : Nat.Prime 6073 := by norm_num
theorem pr97169 : Nat.Prime 97169 := 
  lucas 3 [2, 2, 2, 2, 6073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr6073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr234343 : Nat.Prime 234343 := 
  lucas 3 [2, 3, 3, 47, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1872706382194413091 : Extra.Classified 1872706382194413091 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 463, 59209, 97169, 234343] ⟨pr3, pr463, pr59209, pr97169, pr234343, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr2322269 : Nat.Prime 2322269 := 
  lucas 2 [2, 2, 13, 17, 37, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr37, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7229971167619 : Nat.Prime 7229971167619 := 
  lucas 10 [2, 3, 139, 3733, 2322269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr3733, pr2322269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1872815581404188689 : Extra.Classified 1872815581404188689 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 7, 2467, 7229971167619] ⟨pr3, pr5, pr7, pr2467, pr7229971167619, trivial⟩ (by decide +kernel)⟩
theorem pr3739 : Nat.Prime 3739 := by norm_num
theorem pr4057 : Nat.Prime 4057 := by norm_num
theorem pr557899 : Nat.Prime 557899 := 
  lucas 3 [2, 3, 11, 79, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr79, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1452768997 : Nat.Prime 1452768997 := 
  lucas 2 [2, 2, 3, 7, 31, 557899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31, pr557899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1873164686516785019 : Extra.Classified 1873164686516785019 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 17, 3739, 4057, 1452768997] ⟨pr5, pr17, pr3739, pr4057, pr1452768997, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1862296362048384371, 1862446698555256433, 1862923670036416523, 1864654087299029023, 1864812832036749659, 1864933102080839533, 1865186047780368041, 1865397498402670859, 1865486631461251999, 1865956171341408059, 1866016128074380123, 1866453985066673857, 1866522024759634589, 1868156364496501741, 1868615403632872283, 1870086025716486421, 1870229699612028427, 1871152656910079771, 1871417085882431557, 1871715827079786703, 1871820867187673021, 1872706382194413091, 1872815581404188689, 1873164686516785019]
theorem checked : Safe Extra.Classified entries :=
  cons item1862296362048384371 (
  cons item1862446698555256433 (
  cons item1862923670036416523 (
  cons item1864654087299029023 (
  cons item1864812832036749659 (
  cons item1864933102080839533 (
  cons item1865186047780368041 (
  cons item1865397498402670859 (
  cons item1865486631461251999 (
  cons item1865956171341408059 (
  cons item1866016128074380123 (
  cons item1866453985066673857 (
  cons item1866522024759634589 (
  cons item1868156364496501741 (
  cons item1868615403632872283 (
  cons item1870086025716486421 (
  cons item1870229699612028427 (
  cons item1871152656910079771 (
  cons item1871417085882431557 (
  cons item1871715827079786703 (
  cons item1871820867187673021 (
  cons item1872706382194413091 (
  cons item1872815581404188689 (
  cons item1873164686516785019 (nil))))))))))))))))))))))))
end Sieve.Check15b113
