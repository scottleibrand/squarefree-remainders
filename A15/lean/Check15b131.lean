import Extra
namespace Sieve.Check15b131
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr13184833 : Nat.Prime 13184833 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 43, 1597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr43, pr1597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr78397017019 : Nat.Prime 78397017019 := 
  lucas 10 [2, 3, 991, 13184833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr991, pr13184833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8053 : Nat.Prime 8053 := by norm_num
theorem pr15151948273296169 : Nat.Prime 15151948273296169 := 
  lucas 17 [2, 2, 2, 3, 8053, 78397017019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr8053, pr78397017019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2136424706534760853 : Extra.Classified 2136424706534760853 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 47, 15151948273296169] ⟨pr3, pr47, pr15151948273296169, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr20333 : Nat.Prime 20333 := 
  lucas 3 [2, 2, 13, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr528659 : Nat.Prime 528659 := 
  lucas 2 [2, 13, 20333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr20333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7401227 : Nat.Prime 7401227 := 
  lucas 2 [2, 7, 528659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr528659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr128687071 : Nat.Prime 128687071 := 
  lucas 3 [2, 3, 5, 23, 421, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr421, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41907457875189149 : Nat.Prime 41907457875189149 := 
  lucas 2 [2, 2, 11, 7401227, 128687071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr7401227, pr128687071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2137280351634646607 : Extra.Classified 2137280351634646607 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 41907457875189149] ⟨pr3, pr17, pr41907457875189149, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr20063 : Nat.Prime 20063 := 
  lucas 5 [2, 7, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40127 : Nat.Prime 40127 := 
  lucas 5 [2, 20063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18913 : Nat.Prime 18913 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19934303 : Nat.Prime 19934303 := 
  lucas 7 [2, 17, 31, 18913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr31, pr18913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2137586861409059729 : Extra.Classified 2137586861409059729 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 197, 2713, 40127, 19934303] ⟨pr5, pr197, pr2713, pr40127, pr19934303, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1621216787 : Nat.Prime 1621216787 := 
  lucas 2 [2, 7, 191, 383, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr191, pr383, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82253260509006371 : Nat.Prime 82253260509006371 := 
  lucas 6 [2, 5, 7, 19, 37, 1031, 1621216787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr37, pr1031, pr1621216787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr164506521018012743 : Nat.Prime 164506521018012743 := 
  lucas 5 [2, 82253260509006371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr82253260509006371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2138584773234165691 : Extra.Classified 2138584773234165691 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [13, 164506521018012743] ⟨pr13, pr164506521018012743, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr27211 : Nat.Prime 27211 := 
  lucas 10 [2, 3, 5, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr6983597 : Nat.Prime 6983597 := 
  lucas 2 [2, 2, 977, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr977, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125826139743637513 : Nat.Prime 125826139743637513 := 
  lucas 5 [2, 2, 2, 3, 47, 587, 27211, 6983597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr587, pr27211, pr6983597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2139044375641838233 : Extra.Classified 2139044375641838233 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 125826139743637513] ⟨pr17, pr125826139743637513, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr605369 : Nat.Prime 605369 := 
  lucas 3 [2, 2, 2, 31, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr29063 : Nat.Prime 29063 := 
  lucas 10 [2, 11, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr633378212893 : Nat.Prime 633378212893 := 
  lucas 5 [2, 2, 3, 3, 29063, 605369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29063, pr605369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2139320420104864439 : Extra.Classified 2139320420104864439 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 317, 2131, 633378212893] ⟨pr5, pr317, pr2131, pr633378212893, trivial⟩ (by decide +kernel)⟩
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr15427 : Nat.Prime 15427 := 
  lucas 2 [2, 3, 3, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr524519 : Nat.Prime 524519 := 
  lucas 7 [2, 17, 15427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr15427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049039 : Nat.Prime 1049039 := 
  lucas 17 [2, 524519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr524519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2098079 : Nat.Prime 2098079 := 
  lucas 7 [2, 1049039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1049039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr2394313 : Nat.Prime 2394313 := 
  lucas 5 [2, 2, 2, 3, 67, 1489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr67, pr1489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr598578251 : Nat.Prime 598578251 := 
  lucas 6 [2, 5, 5, 5, 2394313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr2394313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2141248901367112541 : Extra.Classified 2141248901367112541 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 11, 31, 2098079, 598578251] ⟨pr5, pr11, pr31, pr2098079, pr598578251, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr3769 : Nat.Prime 3769 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr3181 : Nat.Prime 3181 := by norm_num
theorem pr19087 : Nat.Prime 19087 := 
  lucas 19 [2, 3, 3181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1488787 : Nat.Prime 1488787 := 
  lucas 2 [2, 3, 13, 19087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr604447523 : Nat.Prime 604447523 := 
  lucas 2 [2, 7, 29, 1488787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr1488787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1208895047 : Nat.Prime 1208895047 := 
  lucas 5 [2, 604447523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr604447523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2578880194592939 : Nat.Prime 2578880194592939 := 
  lucas 2 [2, 283, 3769, 1208895047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr283, pr3769, pr1208895047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2143049441706733333 : Extra.Classified 2143049441706733333 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 277, 2578880194592939] ⟨pr3, pr277, pr2578880194592939, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr47939 : Nat.Prime 47939 := 
  lucas 2 [2, 11, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr313739 : Nat.Prime 313739 := 
  lucas 2 [2, 103, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr627479 : Nat.Prime 627479 := 
  lucas 13 [2, 313739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr313739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr10157836589222767 : Nat.Prime 10157836589222767 := 
  lucas 6 [2, 3, 23, 2447, 47939, 627479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr2447, pr47939, pr627479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2143303520326007933 : Extra.Classified 2143303520326007933 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [211, 10157836589222767] ⟨pr211, pr10157836589222767, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr4373 : Nat.Prime 4373 := by norm_num
theorem pr238744945880173 : Nat.Prime 238744945880173 := 
  lucas 2 [2, 2, 3, 3, 41, 103, 421, 853, 4373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr103, pr421, pr853, pr4373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2143690869058073399 : Extra.Classified 2143690869058073399 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 41, 73, 238744945880173] ⟨pr3, pr41, pr73, pr238744945880173, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr4416641 : Nat.Prime 4416641 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 67, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr67, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1227826199 : Nat.Prime 1227826199 := 
  lucas 13 [2, 139, 4416641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139, pr4416641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69082413260537 : Nat.Prime 69082413260537 := 
  lucas 3 [2, 2, 2, 13, 541, 1227826199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr541, pr1227826199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr714588482766994729 : Nat.Prime 714588482766994729 := 
  lucas 7 [2, 2, 2, 3, 431, 69082413260537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr431, pr69082413260537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2143765448300984699 : Extra.Classified 2143765448300984699 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 714588482766994729] ⟨pr3, pr714588482766994729, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr102439307 : Nat.Prime 102439307 := 
  lucas 2 [2, 151, 163, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr163, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr872782895641 : Nat.Prime 872782895641 := 
  lucas 21 [2, 2, 2, 3, 5, 71, 102439307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr71, pr102439307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2144854365425905513 : Extra.Classified 2144854365425905513 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 29, 47, 601, 872782895641] ⟨pr3, pr29, pr47, pr601, pr872782895641, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr283799 : Nat.Prime 283799 := 
  lucas 23 [2, 17, 17, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8513971 : Nat.Prime 8513971 := 
  lucas 12 [2, 3, 5, 283799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr283799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr442130514031 : Nat.Prime 442130514031 := 
  lucas 6 [2, 3, 3, 5, 577, 8513971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr577, pr8513971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12379654392869 : Nat.Prime 12379654392869 := 
  lucas 2 [2, 2, 7, 442130514031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr442130514031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99037235142953 : Nat.Prime 99037235142953 := 
  lucas 3 [2, 2, 2, 12379654392869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr12379654392869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2145641699372093129 : Extra.Classified 2145641699372093129 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 619, 99037235142953] ⟨pr5, pr7, pr619, pr99037235142953, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr89923 : Nat.Prime 89923 := 
  lucas 3 [2, 3, 7, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2515326157 : Nat.Prime 2515326157 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 37, 89923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr37, pr89923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr977475867219457 : Nat.Prime 977475867219457 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 23, 2515326157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr23, pr2515326157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35189131219900453 : Nat.Prime 35189131219900453 := 
  lucas 5 [2, 2, 3, 3, 977475867219457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr977475867219457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2146537004413927889 : Extra.Classified 2146537004413927889 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [61, 35189131219900453] ⟨pr61, pr35189131219900453, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr4401667 : Nat.Prime 4401667 := 
  lucas 5 [2, 3, 3, 97, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr97, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82141 : Nat.Prime 82141 := 
  lucas 6 [2, 2, 3, 5, 37, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr10133 : Nat.Prime 10133 := 
  lucas 2 [2, 2, 17, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1664669507 : Nat.Prime 1664669507 := 
  lucas 2 [2, 10133, 82141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10133, pr82141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2146905004616373521 : Extra.Classified 2146905004616373521 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [293, 4401667, 1664669507] ⟨pr293, pr4401667, pr1664669507, trivial⟩ (by decide +kernel)⟩
theorem pr37117 : Nat.Prime 37117 := 
  lucas 2 [2, 2, 3, 3, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr148469 : Nat.Prime 148469 := 
  lucas 2 [2, 2, 37117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr783707 : Nat.Prime 783707 := 
  lucas 5 [2, 7, 7, 11, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr11, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6367 : Nat.Prime 6367 := by norm_num
theorem pr4830186869993 : Nat.Prime 4830186869993 := 
  lucas 3 [2, 2, 2, 11, 11, 6367, 783707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr11, pr6367, pr783707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2151399043202972159 : Extra.Classified 2151399043202972159 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 148469, 4830186869993] ⟨pr3, pr148469, pr4830186869993, trivial⟩ (by decide +kernel)⟩
theorem pr2459 : Nat.Prime 2459 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr11047 : Nat.Prime 11047 := 
  lucas 3 [2, 3, 7, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr79399 : Nat.Prime 79399 := 
  lucas 3 [2, 3, 3, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr26422240423 : Nat.Prime 26422240423 := 
  lucas 3 [2, 3, 37, 1499, 79399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr1499, pr79399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2153246636382403153 : Extra.Classified 2153246636382403153 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 2459, 11047, 26422240423] ⟨pr3, pr2459, pr11047, pr26422240423, trivial⟩ (by decide +kernel)⟩
theorem pr31123 : Nat.Prime 31123 := 
  lucas 3 [2, 3, 3, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3719 : Nat.Prime 3719 := by norm_num
theorem pr52067 : Nat.Prime 52067 := 
  lucas 2 [2, 7, 3719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr27763 : Nat.Prime 27763 := 
  lucas 3 [2, 3, 7, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111053 : Nat.Prime 111053 := 
  lucas 2 [2, 2, 27763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr27763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4886333 : Nat.Prime 4886333 := 
  lucas 2 [2, 2, 11, 111053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr111053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4070667204977 : Nat.Prime 4070667204977 := 
  lucas 3 [2, 2, 2, 2, 52067, 4886333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr52067, pr4886333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2153753382148485923 : Extra.Classified 2153753382148485923 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 31123, 4070667204977] ⟨pr17, pr31123, pr4070667204977, trivial⟩ (by decide +kernel)⟩
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr26437 : Nat.Prime 26437 := 
  lucas 5 [2, 2, 3, 2203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1717347521 : Nat.Prime 1717347521 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 7, 29, 26437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr29, pr26437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr83153966966821 : Nat.Prime 83153966966821 := 
  lucas 10 [2, 2, 3, 3, 5, 269, 1717347521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr269, pr1717347521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2154436130143381673 : Extra.Classified 2154436130143381673 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 1993, 83153966966821] ⟨pr13, pr1993, pr83153966966821, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr3229 : Nat.Prime 3229 := by norm_num
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr135593 : Nat.Prime 135593 := 
  lucas 3 [2, 2, 2, 17, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr266304653 : Nat.Prime 266304653 := 
  lucas 2 [2, 2, 491, 135593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr491, pr135593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2156698304240830723 : Extra.Classified 2156698304240830723 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [3, 241, 3229, 3469, 266304653] ⟨pr3, pr241, pr3229, pr3469, pr266304653, trivial⟩ (by decide +kernel)⟩
theorem pr15277 : Nat.Prime 15277 := 
  lucas 6 [2, 2, 3, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr4073731 : Nat.Prime 4073731 := 
  lucas 2 [2, 3, 5, 251, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr251, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr28266715040719 : Nat.Prime 28266715040719 := 
  lucas 3 [2, 3, 7, 11, 23, 653, 4073731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr23, pr653, pr4073731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2159153028385321327 : Extra.Classified 2159153028385321327 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 15277, 28266715040719] ⟨pr5, pr15277, pr28266715040719, trivial⟩ (by decide +kernel)⟩
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr51349 : Nat.Prime 51349 := 
  lucas 10 [2, 2, 3, 11, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr76507 : Nat.Prime 76507 := 
  lucas 2 [2, 3, 41, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12154958275643 : Nat.Prime 12154958275643 := 
  lucas 2 [2, 7, 13, 17, 51349, 76507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr17, pr51349, pr76507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2159534971958664883 : Extra.Classified 2159534971958664883 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 17, 1493, 12154958275643] ⟨pr7, pr17, pr1493, pr12154958275643, trivial⟩ (by decide +kernel)⟩
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr8363 : Nat.Prime 8363 := by norm_num
theorem pr7125277 : Nat.Prime 7125277 := 
  lucas 2 [2, 2, 3, 71, 8363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr71, pr8363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71252771 : Nat.Prime 71252771 := 
  lucas 6 [2, 5, 7125277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7125277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3562638551 : Nat.Prime 3562638551 := 
  lucas 17 [2, 5, 5, 71252771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr71252771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2161565691094188499 : Extra.Classified 2161565691094188499 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 653, 8849, 3562638551] ⟨pr3, pr5, pr7, pr653, pr8849, pr3562638551, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr3853 : Nat.Prime 3853 := by norm_num
theorem pr254299 : Nat.Prime 254299 := 
  lucas 3 [2, 3, 11, 3853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr3853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4577383 : Nat.Prime 4577383 := 
  lucas 5 [2, 3, 3, 254299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr254299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr5769086354519 : Nat.Prime 5769086354519 := 
  lucas 11 [2, 17, 19, 1951, 4577383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr1951, pr4577383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2162317025623620973 : Extra.Classified 2162317025623620973 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 101, 1237, 5769086354519] ⟨pr3, pr101, pr1237, pr5769086354519, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2136424706534760853, 2137280351634646607, 2137586861409059729, 2138584773234165691, 2139044375641838233, 2139320420104864439, 2141248901367112541, 2143049441706733333, 2143303520326007933, 2143690869058073399, 2143765448300984699, 2144854365425905513, 2145641699372093129, 2146537004413927889, 2146905004616373521, 2151399043202972159, 2153246636382403153, 2153753382148485923, 2154436130143381673, 2156698304240830723, 2159153028385321327, 2159534971958664883, 2161565691094188499, 2162317025623620973]
theorem checked : Safe Extra.Classified entries :=
  cons item2136424706534760853 (
  cons item2137280351634646607 (
  cons item2137586861409059729 (
  cons item2138584773234165691 (
  cons item2139044375641838233 (
  cons item2139320420104864439 (
  cons item2141248901367112541 (
  cons item2143049441706733333 (
  cons item2143303520326007933 (
  cons item2143690869058073399 (
  cons item2143765448300984699 (
  cons item2144854365425905513 (
  cons item2145641699372093129 (
  cons item2146537004413927889 (
  cons item2146905004616373521 (
  cons item2151399043202972159 (
  cons item2153246636382403153 (
  cons item2153753382148485923 (
  cons item2154436130143381673 (
  cons item2156698304240830723 (
  cons item2159153028385321327 (
  cons item2159534971958664883 (
  cons item2161565691094188499 (
  cons item2162317025623620973 (nil))))))))))))))))))))))))
end Sieve.Check15b131
