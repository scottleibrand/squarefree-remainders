import Extra
namespace Sieve.Check15b108
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr31153 : Nat.Prime 31153 := 
  lucas 10 [2, 2, 2, 2, 3, 11, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr747673 : Nat.Prime 747673 := 
  lucas 5 [2, 2, 2, 3, 31153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr592157017 : Nat.Prime 592157017 := 
  lucas 10 [2, 2, 2, 3, 3, 11, 747673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr747673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1794269801063965229 : Nat.Prime 1794269801063965229 := 
  lucas 2 [2, 2, 113, 727, 9221, 592157017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr113, pr727, pr9221, pr592157017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1794269801063967277 : Extra.Classified 1794269801063967277 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1794269801063965229] ⟨pr1794269801063965229, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr43441 : Nat.Prime 43441 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260647 : Nat.Prime 260647 := 
  lucas 3 [2, 3, 43441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61423029433 : Nat.Prime 61423029433 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 1091, 260647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr1091, pr260647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30411401794690363 : Nat.Prime 30411401794690363 := 
  lucas 2 [2, 3, 179, 461, 61423029433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr179, pr461, pr61423029433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1794272705886731449 : Extra.Classified 1794272705886731449 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [59, 30411401794690363] ⟨pr59, pr30411401794690363, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2790461 : Nat.Prime 2790461 := 
  lucas 2 [2, 2, 5, 41, 41, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr41, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr775748159 : Nat.Prime 775748159 := 
  lucas 7 [2, 139, 2790461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139, pr2790461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6205985273 : Nat.Prime 6205985273 := 
  lucas 3 [2, 2, 2, 775748159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr775748159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19250966316847 : Nat.Prime 19250966316847 := 
  lucas 3 [2, 3, 11, 47, 6205985273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr47, pr6205985273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1794401821359625781 : Extra.Classified 1794401821359625781 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 5483, 19250966316847] ⟨pr17, pr5483, pr19250966316847, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr52291 : Nat.Prime 52291 := 
  lucas 7 [2, 3, 3, 5, 7, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr176123 : Nat.Prime 176123 := 
  lucas 2 [2, 107, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1056739 : Nat.Prime 1056739 := 
  lucas 2 [2, 3, 176123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr176123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr445660651949 : Nat.Prime 445660651949 := 
  lucas 2 [2, 2, 59, 1787, 1056739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr1787, pr1056739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1794411168632017499 : Extra.Classified 1794411168632017499 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 11, 52291, 445660651949] ⟨pr7, pr11, pr52291, pr445660651949, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr13931 : Nat.Prime 13931 := 
  lucas 2 [2, 5, 7, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr78049 : Nat.Prime 78049 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1404883 : Nat.Prime 1404883 := 
  lucas 2 [2, 3, 3, 78049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr78049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr95531 : Nat.Prime 95531 := 
  lucas 2 [2, 5, 41, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr764249 : Nat.Prime 764249 := 
  lucas 3 [2, 2, 2, 95531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr95531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr128841651344041 : Nat.Prime 128841651344041 := 
  lucas 7 [2, 2, 2, 3, 5, 764249, 1404883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr764249, pr1404883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1794893044873835299 : Extra.Classified 1794893044873835299 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [13931, 128841651344041] ⟨pr13931, pr128841651344041, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr2879 : Nat.Prime 2879 := by norm_num
theorem pr3287819 : Nat.Prime 3287819 := 
  lucas 2 [2, 571, 2879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr571, pr2879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr21562003 : Nat.Prime 21562003 := 
  lucas 2 [2, 3, 3, 7, 11, 47, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr47, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26003775619 : Nat.Prime 26003775619 := 
  lucas 10 [2, 3, 3, 67, 21562003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr67, pr21562003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1795409858589586229 : Extra.Classified 1795409858589586229 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 3287819, 26003775619] ⟨pr3, pr7, pr3287819, pr26003775619, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1554881 : Nat.Prime 1554881 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 43, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr43, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16273 : Nat.Prime 16273 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr21851 : Nat.Prime 21851 := 
  lucas 6 [2, 5, 5, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr17743013 : Nat.Prime 17743013 := 
  lucas 3 [2, 2, 7, 29, 21851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr29, pr21851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35486027 : Nat.Prime 35486027 := 
  lucas 2 [2, 17743013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17743013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1154928234743 : Nat.Prime 1154928234743 := 
  lucas 5 [2, 16273, 35486027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16273, pr35486027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1795775968565430599 : Extra.Classified 1795775968565430599 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1554881, 1154928234743] ⟨pr1554881, pr1154928234743, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr10181 : Nat.Prime 10181 := 
  lucas 2 [2, 2, 5, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr1597229 : Nat.Prime 1597229 := 
  lucas 2 [2, 2, 419, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr419, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14830386265489 : Nat.Prime 14830386265489 := 
  lucas 13 [2, 2, 2, 2, 3, 19, 10181, 1597229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr10181, pr1597229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1797309341900877431 : Extra.Classified 1797309341900877431 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 29, 199, 14830386265489] ⟨pr3, pr7, pr29, pr199, pr14830386265489, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr46105667 : Nat.Prime 46105667 := 
  lucas 2 [2, 17, 19, 149, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr149, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18217 : Nat.Prime 18217 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr309506831 : Nat.Prime 309506831 := 
  lucas 7 [2, 5, 1699, 18217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1699, pr18217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1857040987 : Nat.Prime 1857040987 := 
  lucas 2 [2, 3, 309506831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr309506831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1798022380391441957 : Extra.Classified 1798022380391441957 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 46105667, 1857040987] ⟨pr3, pr7, pr46105667, pr1857040987, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr106441 : Nat.Prime 106441 := 
  lucas 7 [2, 2, 2, 3, 5, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr118788157 : Nat.Prime 118788157 := 
  lucas 2 [2, 2, 3, 3, 31, 106441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr106441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr426193 : Nat.Prime 426193 := 
  lucas 7 [2, 2, 2, 2, 3, 13, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4261931 : Nat.Prime 4261931 := 
  lucas 2 [2, 5, 426193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr426193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136381793 : Nat.Prime 136381793 := 
  lucas 3 [2, 2, 2, 2, 2, 4261931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr4261931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1798260144109632659 : Extra.Classified 1798260144109632659 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 37, 118788157, 136381793] ⟨pr3, pr37, pr118788157, pr136381793, trivial⟩ (by decide +kernel)⟩
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr113910077 : Nat.Prime 113910077 := 
  lucas 2 [2, 2, 7, 23, 73, 2423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr73, pr2423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr163574870573 : Nat.Prime 163574870573 := 
  lucas 2 [2, 2, 359, 113910077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr359, pr113910077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2290048188023 : Nat.Prime 2290048188023 := 
  lucas 5 [2, 7, 163574870573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr163574870573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1798390872391780109 : Extra.Classified 1798390872391780109 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 67, 3907, 2290048188023] ⟨pr3, pr67, pr3907, pr2290048188023, trivial⟩ (by decide +kernel)⟩
theorem pr4049 : Nat.Prime 4049 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr16963 : Nat.Prime 16963 := 
  lucas 2 [2, 3, 11, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373187 : Nat.Prime 373187 := 
  lucas 2 [2, 11, 16963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr16963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65680913 : Nat.Prime 65680913 := 
  lucas 3 [2, 2, 2, 2, 11, 373187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr373187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr225499 : Nat.Prime 225499 := 
  lucas 10 [2, 3, 7, 7, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599696588321767631 : Nat.Prime 599696588321767631 := 
  lucas 7 [2, 5, 4049, 225499, 65680913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4049, pr225499, pr65680913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1799089764965303917 : Extra.Classified 1799089764965303917 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 599696588321767631] ⟨pr3, pr599696588321767631, trivial⟩ (by decide +kernel)⟩
theorem pr3299 : Nat.Prime 3299 := by norm_num
theorem pr26393 : Nat.Prime 26393 := 
  lucas 3 [2, 2, 2, 3299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr55109 : Nat.Prime 55109 := 
  lucas 2 [2, 2, 23, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75389113 : Nat.Prime 75389113 := 
  lucas 5 [2, 2, 2, 3, 3, 19, 55109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr19, pr55109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr13635176533633 : Nat.Prime 13635176533633 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 157, 75389113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr157, pr75389113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1799366071260878849 : Extra.Classified 1799366071260878849 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 26393, 13635176533633] ⟨pr5, pr26393, pr13635176533633, trivial⟩ (by decide +kernel)⟩
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr669448333 : Nat.Prime 669448333 := 
  lucas 2 [2, 2, 3, 3, 7, 457, 5813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr457, pr5813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172717669914001 : Nat.Prime 172717669914001 := 
  lucas 17 [2, 2, 2, 2, 3, 5, 5, 5, 43, 669448333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr43, pr669448333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1800236273513632679 : Extra.Classified 1800236273513632679 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 1489, 172717669914001] ⟨pr7, pr1489, pr172717669914001, trivial⟩ (by decide +kernel)⟩
theorem pr12703 : Nat.Prime 12703 := 
  lucas 3 [2, 3, 29, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr685963 : Nat.Prime 685963 := 
  lucas 2 [2, 3, 3, 3, 12703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr12703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr46691 : Nat.Prime 46691 := 
  lucas 2 [2, 5, 7, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3361753 : Nat.Prime 3361753 := 
  lucas 7 [2, 2, 2, 3, 3, 46691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr46691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33617531 : Nat.Prime 33617531 := 
  lucas 2 [2, 5, 3361753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3361753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138168052411 : Nat.Prime 138168052411 := 
  lucas 2 [2, 3, 5, 137, 33617531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr137, pr33617531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1800785262984130091 : Extra.Classified 1800785262984130091 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [19, 685963, 138168052411] ⟨pr19, pr685963, pr138168052411, trivial⟩ (by decide +kernel)⟩
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr24371 : Nat.Prime 24371 := 
  lucas 2 [2, 5, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35971597 : Nat.Prime 35971597 := 
  lucas 2 [2, 2, 3, 3, 41, 24371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr24371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2687 : Nat.Prime 2687 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr11903 : Nat.Prime 11903 := 
  lucas 5 [2, 11, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20708866306755307 : Nat.Prime 20708866306755307 := 
  lucas 5 [2, 3, 3, 2687, 11903, 35971597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2687, pr11903, pr35971597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1801671368687712733 : Extra.Classified 1801671368687712733 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 29, 20708866306755307] ⟨pr3, pr29, pr20708866306755307, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr58237 : Nat.Prime 58237 := 
  lucas 15 [2, 2, 3, 23, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr16573 : Nat.Prime 16573 := 
  lucas 2 [2, 2, 3, 1381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278762599879 : Nat.Prime 278762599879 := 
  lucas 6 [2, 3, 7, 557, 719, 16573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr557, pr719, pr16573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1802007025736018917 : Extra.Classified 1802007025736018917 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 37, 58237, 278762599879] ⟨pr3, pr37, pr58237, pr278762599879, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr558913 : Nat.Prime 558913 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 41, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr41, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr3831907529 : Nat.Prime 3831907529 := 
  lucas 3 [2, 2, 2, 857, 558913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr857, pr558913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr879499416056081 : Nat.Prime 879499416056081 := 
  lucas 3 [2, 2, 2, 2, 5, 19, 151, 3831907529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr19, pr151, pr3831907529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1802094303498910481 : Extra.Classified 1802094303498910481 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 683, 879499416056081] ⟨pr3, pr683, pr879499416056081, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr14747 : Nat.Prime 14747 := 
  lucas 2 [2, 73, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51769 : Nat.Prime 51769 := 
  lucas 19 [2, 2, 2, 3, 3, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr4412411 : Nat.Prime 4412411 := 
  lucas 6 [2, 5, 163, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr163, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1802200877648214059 : Extra.Classified 1802200877648214059 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 107, 14747, 51769, 4412411] ⟨pr5, pr107, pr14747, pr51769, pr4412411, trivial⟩ (by decide +kernel)⟩
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr99709 : Nat.Prime 99709 := 
  lucas 10 [2, 2, 3, 7, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr44952463 : Nat.Prime 44952463 := 
  lucas 3 [2, 3, 3, 3, 347, 2399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr347, pr2399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179809853 : Nat.Prime 179809853 := 
  lucas 2 [2, 2, 44952463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr44952463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6026507033149 : Nat.Prime 6026507033149 := 
  lucas 2 [2, 2, 3, 3, 7, 7, 19, 179809853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr19, pr179809853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1802690969304760931 : Extra.Classified 1802690969304760931 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 99709, 6026507033149] ⟨pr3, pr99709, pr6026507033149, trivial⟩ (by decide +kernel)⟩
theorem pr3041 : Nat.Prime 3041 := by norm_num
theorem pr5701 : Nat.Prime 5701 := by norm_num
theorem pr9181 : Nat.Prime 9181 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr78163 : Nat.Prime 78163 := 
  lucas 3 [2, 3, 7, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1803959032571436883 : Extra.Classified 1803959032571436883 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 29, 3041, 5701, 9181, 78163] ⟨pr5, pr29, pr3041, pr5701, pr9181, pr78163, trivial⟩ (by decide +kernel)⟩
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr4021 : Nat.Prime 4021 := by norm_num
theorem pr17700443 : Nat.Prime 17700443 := 
  lucas 2 [2, 31, 71, 4021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr71, pr4021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr46519879481969 : Nat.Prime 46519879481969 := 
  lucas 3 [2, 2, 2, 2, 277, 593, 17700443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr277, pr593, pr17700443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1804366565467135699 : Extra.Classified 1804366565467135699 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 1847, 46519879481969] ⟨pr3, pr7, pr1847, pr46519879481969, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr76631 : Nat.Prime 76631 := 
  lucas 7 [2, 5, 79, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr79, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1379359 : Nat.Prime 1379359 := 
  lucas 3 [2, 3, 3, 76631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr76631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2683 : Nat.Prime 2683 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr10222231 : Nat.Prime 10222231 := 
  lucas 13 [2, 3, 5, 127, 2683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr127, pr2683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1804745669599262387 : Extra.Classified 1804745669599262387 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 7, 23, 53, 1379359, 10222231] ⟨pr3, pr5, pr7, pr23, pr53, pr1379359, pr10222231, trivial⟩ (by decide +kernel)⟩
theorem pr32801 : Nat.Prime 32801 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr38447 : Nat.Prime 38447 := 
  lucas 5 [2, 47, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86275069 : Nat.Prime 86275069 := 
  lucas 2 [2, 2, 3, 11, 17, 38447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr17, pr38447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1804802469366437441 : Nat.Prime 1804802469366437441 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 1993, 32801, 86275069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr1993, pr32801, pr86275069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1804802469366437473 : Extra.Classified 1804802469366437473 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1804802469366437441] ⟨pr1804802469366437441, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1794269801063967277, 1794272705886731449, 1794401821359625781, 1794411168632017499, 1794893044873835299, 1795409858589586229, 1795775968565430599, 1797309341900877431, 1798022380391441957, 1798260144109632659, 1798390872391780109, 1799089764965303917, 1799366071260878849, 1800236273513632679, 1800785262984130091, 1801671368687712733, 1802007025736018917, 1802094303498910481, 1802200877648214059, 1802690969304760931, 1803959032571436883, 1804366565467135699, 1804745669599262387, 1804802469366437473]
theorem checked : Safe Extra.Classified entries :=
  cons item1794269801063967277 (
  cons item1794272705886731449 (
  cons item1794401821359625781 (
  cons item1794411168632017499 (
  cons item1794893044873835299 (
  cons item1795409858589586229 (
  cons item1795775968565430599 (
  cons item1797309341900877431 (
  cons item1798022380391441957 (
  cons item1798260144109632659 (
  cons item1798390872391780109 (
  cons item1799089764965303917 (
  cons item1799366071260878849 (
  cons item1800236273513632679 (
  cons item1800785262984130091 (
  cons item1801671368687712733 (
  cons item1802007025736018917 (
  cons item1802094303498910481 (
  cons item1802200877648214059 (
  cons item1802690969304760931 (
  cons item1803959032571436883 (
  cons item1804366565467135699 (
  cons item1804745669599262387 (
  cons item1804802469366437473 (nil))))))))))))))))))))))))
end Sieve.Check15b108
