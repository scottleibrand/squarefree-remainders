import Extra
namespace Sieve.Check15b12
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr35869 : Nat.Prime 35869 := 
  lucas 10 [2, 2, 3, 7, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr2832291023 : Nat.Prime 2832291023 := 
  lucas 5 [2, 11, 37, 1151, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr37, pr1151, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5664582047 : Nat.Prime 5664582047 := 
  lucas 5 [2, 2832291023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2832291023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22350118278822731 : Nat.Prime 22350118278822731 := 
  lucas 2 [2, 5, 11, 35869, 5664582047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr35869, pr5664582047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item379952010739990523 : Extra.Classified 379952010739990523 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 22350118278822731] ⟨pr17, pr22350118278822731, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr230743 : Nat.Prime 230743 := 
  lucas 5 [2, 3, 3, 3, 4273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr4273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr14691868297 : Nat.Prime 14691868297 := 
  lucas 5 [2, 2, 2, 3, 7, 379, 230743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr379, pr230743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4936467747793 : Nat.Prime 4936467747793 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 14691868297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr14691868297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item381801225017555023 : Extra.Classified 381801225017555023 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 29, 127, 4936467747793] ⟨pr3, pr7, pr29, pr127, pr4936467747793, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr38039 : Nat.Prime 38039 := 
  lucas 7 [2, 7, 11, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2282341 : Nat.Prime 2282341 := 
  lucas 2 [2, 2, 3, 5, 38039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr38039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr127276757716638727 : Nat.Prime 127276757716638727 := 
  lucas 3 [2, 3, 3, 3, 7, 7, 19, 19, 79, 739, 2282341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr7, pr19, pr19, pr79, pr739, pr2282341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item381830273149920277 : Extra.Classified 381830273149920277 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 127276757716638727] ⟨pr3, pr127276757716638727, trivial⟩ (by decide +kernel)⟩
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr88523 : Nat.Prime 88523 := 
  lucas 2 [2, 7, 6323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr82361 : Nat.Prime 82361 := 
  lucas 3 [2, 2, 2, 5, 29, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr29, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99155462120801 : Nat.Prime 99155462120801 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 17, 82361, 88523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr17, pr82361, pr88523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item382442617399930481 : Extra.Classified 382442617399930481 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 19, 29, 99155462120801] ⟨pr7, pr19, pr29, pr99155462120801, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr13693 : Nat.Prime 13693 := 
  lucas 6 [2, 2, 3, 7, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54773 : Nat.Prime 54773 := 
  lucas 2 [2, 2, 13693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4909 : Nat.Prime 4909 := by norm_num
theorem pr107999 : Nat.Prime 107999 := 
  lucas 13 [2, 11, 4909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1747181176486721 : Nat.Prime 1747181176486721 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 13, 71, 54773, 107999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr13, pr71, pr54773, pr107999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item382632677650592923 : Extra.Classified 382632677650592923 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 73, 1747181176486721] ⟨pr3, pr73, pr1747181176486721, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr520411 : Nat.Prime 520411 := 
  lucas 2 [2, 3, 5, 11, 19, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr19, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr22073 : Nat.Prime 22073 := 
  lucas 3 [2, 2, 2, 31, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1772947507 : Nat.Prime 1772947507 := 
  lucas 2 [2, 3, 11, 1217, 22073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1217, pr22073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item382904474802147839 : Extra.Classified 382904474802147839 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 83, 520411, 1772947507] ⟨pr5, pr83, pr520411, pr1772947507, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr41809 : Nat.Prime 41809 := 
  lucas 21 [2, 2, 2, 2, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7274767 : Nat.Prime 7274767 := 
  lucas 5 [2, 3, 29, 41809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr41809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29099069 : Nat.Prime 29099069 := 
  lucas 2 [2, 2, 7274767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7274767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76653402850674409 : Nat.Prime 76653402850674409 := 
  lucas 13 [2, 2, 2, 3, 11, 23, 463, 937, 29099069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr23, pr463, pr937, pr29099069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item383267014253380237 : Extra.Classified 383267014253380237 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 76653402850674409] ⟨pr5, pr76653402850674409, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr210923 : Nat.Prime 210923 := 
  lucas 2 [2, 163, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421847 : Nat.Prime 421847 := 
  lucas 5 [2, 210923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr210923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr35080951 : Nat.Prime 35080951 := 
  lucas 12 [2, 3, 5, 5, 271, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr271, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181999973789 : Nat.Prime 181999973789 := 
  lucas 2 [2, 2, 1297, 35080951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1297, pr35080951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item383880714714841423 : Extra.Classified 383880714714841423 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 421847, 181999973789] ⟨pr5, pr421847, pr181999973789, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr1987217 : Nat.Prime 1987217 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr2851231 : Nat.Prime 2851231 := 
  lucas 3 [2, 3, 5, 101, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr101, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item384682736986228507 : Extra.Classified 384682736986228507 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 53, 61, 1987217, 2851231] ⟨pr3, pr7, pr53, pr61, pr1987217, pr2851231, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr9293 : Nat.Prime 9293 := by norm_num
theorem pr1616983 : Nat.Prime 1616983 := 
  lucas 3 [2, 3, 29, 9293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr9293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr79620242921 : Nat.Prime 79620242921 := 
  lucas 3 [2, 2, 2, 5, 1231, 1616983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1231, pr1616983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr159240485843 : Nat.Prime 159240485843 := 
  lucas 2 [2, 79620242921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79620242921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81212647779931 : Nat.Prime 81212647779931 := 
  lucas 2 [2, 3, 5, 17, 159240485843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr159240485843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3735781797876827 : Nat.Prime 3735781797876827 := 
  lucas 2 [2, 23, 81212647779931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr81212647779931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item384785525181313183 : Extra.Classified 384785525181313183 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [103, 3735781797876827] ⟨pr103, pr3735781797876827, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr65963 : Nat.Prime 65963 := 
  lucas 2 [2, 13, 43, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr43, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr310223 : Nat.Prime 310223 := 
  lucas 7 [2, 11, 59, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr59, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6204461 : Nat.Prime 6204461 := 
  lucas 2 [2, 2, 5, 310223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr310223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14009672939 : Nat.Prime 14009672939 := 
  lucas 2 [2, 1129, 6204461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1129, pr6204461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item385358063383382233 : Extra.Classified 385358063383382233 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 139, 65963, 14009672939] ⟨pr3, pr139, pr65963, pr14009672939, trivial⟩ (by decide +kernel)⟩
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr1857773 : Nat.Prime 1857773 := 
  lucas 2 [2, 2, 7, 43, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr43, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5009 : Nat.Prime 5009 := by norm_num
theorem pr390703 : Nat.Prime 390703 := 
  lucas 3 [2, 3, 13, 5009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr5009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr801324582798577 : Nat.Prime 801324582798577 := 
  lucas 5 [2, 2, 2, 2, 3, 23, 390703, 1857773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr390703, pr1857773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item385437124326131921 : Extra.Classified 385437124326131921 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 37, 801324582798577] ⟨pr13, pr37, pr801324582798577, trivial⟩ (by decide +kernel)⟩
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr75329 : Nat.Prime 75329 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150659 : Nat.Prime 150659 := 
  lucas 2 [2, 75329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr75329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr301319 : Nat.Prime 301319 := 
  lucas 7 [2, 150659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr150659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2410553 : Nat.Prime 2410553 := 
  lucas 3 [2, 2, 2, 301319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr301319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9521 : Nat.Prime 9521 := by norm_num
theorem pr1881971759267 : Nat.Prime 1881971759267 := 
  lucas 2 [2, 41, 9521, 2410553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr9521, pr2410553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item385666826711308573 : Extra.Classified 385666826711308573 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 83, 823, 1881971759267] ⟨pr3, pr83, pr823, pr1881971759267, trivial⟩ (by decide +kernel)⟩
theorem pr5927 : Nat.Prime 5927 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr23537 : Nat.Prime 23537 := 
  lucas 3 [2, 2, 2, 2, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15731 : Nat.Prime 15731 := 
  lucas 2 [2, 5, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3527 : Nat.Prime 3527 := by norm_num
theorem pr554832371 : Nat.Prime 554832371 := 
  lucas 2 [2, 5, 3527, 15731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3527, pr15731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item387006117813387209 : Extra.Classified 387006117813387209 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 5927, 23537, 554832371] ⟨pr5, pr5927, pr23537, pr554832371, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr29231 : Nat.Prime 29231 := 
  lucas 13 [2, 5, 37, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr584621 : Nat.Prime 584621 := 
  lucas 13 [2, 2, 5, 29231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr402105831527 : Nat.Prime 402105831527 := 
  lucas 5 [2, 7, 73, 673, 584621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr73, pr673, pr584621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item387179260954890329 : Extra.Classified 387179260954890329 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [331, 2909, 402105831527] ⟨pr331, pr2909, pr402105831527, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr424889 : Nat.Prime 424889 := 
  lucas 3 [2, 2, 2, 173, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr173, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr67789 : Nat.Prime 67789 := 
  lucas 6 [2, 2, 3, 3, 7, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5558699 : Nat.Prime 5558699 := 
  lucas 2 [2, 41, 67789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr67789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1400792149 : Nat.Prime 1400792149 := 
  lucas 6 [2, 2, 3, 3, 7, 5558699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr5558699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item387462945183096127 : Extra.Classified 387462945183096127 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 31, 424889, 1400792149] ⟨pr3, pr7, pr31, pr424889, pr1400792149, trivial⟩ (by decide +kernel)⟩
theorem pr5003 : Nat.Prime 5003 := by norm_num
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr91249 : Nat.Prime 91249 := 
  lucas 17 [2, 2, 2, 2, 3, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3463 : Nat.Prime 3463 := by norm_num
theorem pr34631 : Nat.Prime 34631 := 
  lucas 7 [2, 5, 3463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8172917 : Nat.Prime 8172917 := 
  lucas 2 [2, 2, 59, 34631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr34631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr849983369 : Nat.Prime 849983369 := 
  lucas 3 [2, 2, 2, 13, 8172917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr8172917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item388033342586722739 : Extra.Classified 388033342586722739 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5003, 91249, 849983369] ⟨pr5003, pr91249, pr849983369, trivial⟩ (by decide +kernel)⟩
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr11633 : Nat.Prime 11633 := 
  lucas 3 [2, 2, 2, 2, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2233537 : Nat.Prime 2233537 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 11633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr140663 : Nat.Prime 140663 := 
  lucas 5 [2, 53, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281327 : Nat.Prime 281327 := 
  lucas 5 [2, 140663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr140663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1687963 : Nat.Prime 1687963 := 
  lucas 2 [2, 3, 281327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr281327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6751853 : Nat.Prime 6751853 := 
  lucas 2 [2, 2, 1687963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1687963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item388428786066529433 : Extra.Classified 388428786066529433 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [43, 599, 2233537, 6751853] ⟨pr43, pr599, pr2233537, pr6751853, trivial⟩ (by decide +kernel)⟩
theorem pr6871 : Nat.Prime 6871 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr32099 : Nat.Prime 32099 := 
  lucas 2 [2, 11, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1762492841 : Nat.Prime 1762492841 := 
  lucas 3 [2, 2, 2, 5, 59, 463, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr59, pr463, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item388721724679108973 : Extra.Classified 388721724679108973 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [6871, 32099, 1762492841] ⟨pr6871, pr32099, pr1762492841, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr16139 : Nat.Prime 16139 := 
  lucas 2 [2, 8069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7867 : Nat.Prime 7867 := by norm_num
theorem pr31469 : Nat.Prime 31469 := 
  lucas 2 [2, 2, 7867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr440567 : Nat.Prime 440567 := 
  lucas 5 [2, 7, 31469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22028351 : Nat.Prime 22028351 := 
  lucas 7 [2, 5, 5, 440567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr440567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44056703 : Nat.Prime 44056703 := 
  lucas 5 [2, 22028351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22028351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item390292808444092283 : Extra.Classified 390292808444092283 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 139, 359, 16139, 44056703] ⟨pr11, pr139, pr359, pr16139, pr44056703, trivial⟩ (by decide +kernel)⟩
theorem pr13681 : Nat.Prime 13681 := 
  lucas 22 [2, 2, 2, 2, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr32939 : Nat.Prime 32939 := 
  lucas 2 [2, 43, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263513 : Nat.Prime 263513 := 
  lucas 3 [2, 2, 2, 32939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr32939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr36133091 : Nat.Prime 36133091 := 
  lucas 6 [2, 5, 7, 7, 37, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr37, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item390792533741976433 : Extra.Classified 390792533741976433 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 13681, 263513, 36133091] ⟨pr3, pr13681, pr263513, pr36133091, trivial⟩ (by decide +kernel)⟩
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr26141 : Nat.Prime 26141 := 
  lucas 2 [2, 2, 5, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9533 : Nat.Prime 9533 := by norm_num
theorem pr13918181 : Nat.Prime 13918181 := 
  lucas 2 [2, 2, 5, 73, 9533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr73, pr9533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10271617579 : Nat.Prime 10271617579 := 
  lucas 10 [2, 3, 3, 41, 13918181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr13918181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr534124114109 : Nat.Prime 534124114109 := 
  lucas 2 [2, 2, 13, 10271617579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr10271617579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1068248228219 : Nat.Prime 1068248228219 := 
  lucas 2 [2, 534124114109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr534124114109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2136496456439 : Nat.Prime 2136496456439 := 
  lucas 7 [2, 1068248228219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1068248228219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item390951077074407389 : Extra.Classified 390951077074407389 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 26141, 2136496456439] ⟨pr7, pr26141, pr2136496456439, trivial⟩ (by decide +kernel)⟩
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr4903 : Nat.Prime 4903 := by norm_num
theorem pr56825771 : Nat.Prime 56825771 := 
  lucas 2 [2, 5, 19, 61, 4903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr61, pr4903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149339944612673 : Nat.Prime 149339944612673 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 11, 3733, 56825771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr3733, pr56825771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item393510754054393357 : Extra.Classified 393510754054393357 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 17, 31, 149339944612673] ⟨pr5, pr17, pr31, pr149339944612673, trivial⟩ (by decide +kernel)⟩
theorem pr56053 : Nat.Prime 56053 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr285251 : Nat.Prime 285251 := 
  lucas 2 [2, 5, 5, 5, 7, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr7032022485053 : Nat.Prime 7032022485053 := 
  lucas 2 [2, 2, 61, 71, 1423, 285251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr71, pr1423, pr285251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item394165956354676321 : Extra.Classified 394165956354676321 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [56053, 7032022485053] ⟨pr56053, pr7032022485053, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [379952010739990523, 381801225017555023, 381830273149920277, 382442617399930481, 382632677650592923, 382904474802147839, 383267014253380237, 383880714714841423, 384682736986228507, 384785525181313183, 385358063383382233, 385437124326131921, 385666826711308573, 387006117813387209, 387179260954890329, 387462945183096127, 388033342586722739, 388428786066529433, 388721724679108973, 390292808444092283, 390792533741976433, 390951077074407389, 393510754054393357, 394165956354676321]
theorem checked : Safe Extra.Classified entries :=
  cons item379952010739990523 (
  cons item381801225017555023 (
  cons item381830273149920277 (
  cons item382442617399930481 (
  cons item382632677650592923 (
  cons item382904474802147839 (
  cons item383267014253380237 (
  cons item383880714714841423 (
  cons item384682736986228507 (
  cons item384785525181313183 (
  cons item385358063383382233 (
  cons item385437124326131921 (
  cons item385666826711308573 (
  cons item387006117813387209 (
  cons item387179260954890329 (
  cons item387462945183096127 (
  cons item388033342586722739 (
  cons item388428786066529433 (
  cons item388721724679108973 (
  cons item390292808444092283 (
  cons item390792533741976433 (
  cons item390951077074407389 (
  cons item393510754054393357 (
  cons item394165956354676321 (nil))))))))))))))))))))))))
end Sieve.Check15b12
