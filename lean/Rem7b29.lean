import Basic
namespace Sieve.Rem7b29
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item92826049212551383 : PrimeCert.Good 11 92826049212551383 :=
  composite 97 (by decide +kernel)
theorem item92896519076985103 : PrimeCert.Good 11 92896519076985103 :=
  composite 73 (by decide +kernel)
theorem item92968239377168107 : PrimeCert.Good 11 92968239377168107 :=
  composite 29 (by decide +kernel)
theorem item93035318168947039 : PrimeCert.Good 11 93035318168947039 :=
  composite 151 (by decide +kernel)
theorem item93039622317392731 : PrimeCert.Good 11 93039622317392731 :=
  composite 127 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr50291 : Nat.Prime 50291 := 
  lucas 2 [2, 5, 47, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr277483 : Nat.Prime 277483 := 
  lucas 3 [2, 3, 103, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1333649 : Nat.Prime 1333649 := 
  lucas 3 [2, 2, 2, 2, 19, 41, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr41, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item93054675833304487 : PrimeCert.Good 11 93054675833304487 :=
  fun _ => ⟨1, by decide, by decide, success [5, 50291, 277483, 1333649] ⟨pr5, pr50291, pr277483, pr1333649, trivial⟩ (by decide +kernel)⟩
theorem item93128675207732287 : PrimeCert.Good 11 93128675207732287 :=
  composite 131 (by decide +kernel)
theorem item93145240299924583 : PrimeCert.Good 11 93145240299924583 :=
  composite 449 (by decide +kernel)
theorem item93178280724076087 : PrimeCert.Good 11 93178280724076087 :=
  composite 571 (by decide +kernel)
theorem item93182033220644383 : PrimeCert.Good 11 93182033220644383 :=
  composite 1082971 (by decide +kernel)
theorem item93242833348283539 : PrimeCert.Good 11 93242833348283539 :=
  composite 23528191 (by decide +kernel)
theorem item93248321017721083 : PrimeCert.Good 11 93248321017721083 :=
  composite 43 (by decide +kernel)
theorem item93253832829783907 : PrimeCert.Good 11 93253832829783907 :=
  composite 29 (by decide +kernel)
theorem item93284216684239723 : PrimeCert.Good 11 93284216684239723 :=
  composite 12183247 (by decide +kernel)
theorem item93327169393810879 : PrimeCert.Good 11 93327169393810879 :=
  composite 79 (by decide +kernel)
theorem item93347116086260131 : PrimeCert.Good 11 93347116086260131 :=
  composite 163 (by decide +kernel)
theorem item93418515000187927 : PrimeCert.Good 11 93418515000187927 :=
  composite 11 (by decide +kernel)
theorem item93430948585518727 : PrimeCert.Good 11 93430948585518727 :=
  composite 487 (by decide +kernel)
theorem item93510000069973351 : PrimeCert.Good 11 93510000069973351 :=
  composite 19 (by decide +kernel)
theorem item93515921349921907 : PrimeCert.Good 11 93515921349921907 :=
  composite 179 (by decide +kernel)
theorem item93532460020433683 : PrimeCert.Good 11 93532460020433683 :=
  composite 797 (by decide +kernel)
theorem item93550186125590839 : PrimeCert.Good 11 93550186125590839 :=
  composite 1409 (by decide +kernel)
theorem item93588457042065031 : PrimeCert.Good 11 93588457042065031 :=
  composite 1979 (by decide +kernel)
theorem item93640999701008635 : PrimeCert.Good 11 93640999701008635 :=
  composite 5 (by decide +kernel)
theorem item93855345269931907 : PrimeCert.Good 11 93855345269931907 :=
  composite 17 (by decide +kernel)
theorem item93888459757850731 : PrimeCert.Good 11 93888459757850731 :=
  composite 311 (by decide +kernel)
theorem item93902605131391531 : PrimeCert.Good 11 93902605131391531 :=
  composite 13729 (by decide +kernel)
theorem item93939136383014539 : PrimeCert.Good 11 93939136383014539 :=
  composite 461 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr56477 : Nat.Prime 56477 := 
  lucas 2 [2, 2, 7, 2017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2161939561 : Nat.Prime 2161939561 := 
  lucas 7 [2, 2, 2, 3, 5, 11, 29, 56477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr29, pr56477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94087278917967679 : PrimeCert.Good 11 94087278917967679 :=
  fun _ => ⟨9, by decide, by decide, success [7, 17, 229, 1597, 2161939561] ⟨pr7, pr17, pr229, pr1597, pr2161939561, trivial⟩ (by decide +kernel)⟩
theorem item94093107392696623 : PrimeCert.Good 11 94093107392696623 :=
  composite 29 (by decide +kernel)
theorem item94097155778946223 : PrimeCert.Good 11 94097155778946223 :=
  composite 9239 (by decide +kernel)
theorem item94102709745225427 : PrimeCert.Good 11 94102709745225427 :=
  composite 1868793869 (by decide +kernel)
theorem item94149939184167283 : PrimeCert.Good 11 94149939184167283 :=
  composite 31 (by decide +kernel)
theorem item94284279824068483 : PrimeCert.Good 11 94284279824068483 :=
  composite 67 (by decide +kernel)
theorem item94290849970355383 : PrimeCert.Good 11 94290849970355383 :=
  composite 29 (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr226267 : Nat.Prime 226267 := 
  lucas 5 [2, 3, 43, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr402587 : Nat.Prime 402587 := 
  lucas 2 [2, 101, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr365643901054207 : Nat.Prime 365643901054207 := 
  lucas 3 [2, 3, 3, 223, 226267, 402587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr223, pr226267, pr402587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94336126471985407 : PrimeCert.Good 11 94336126471985407 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 43, 365643901054207] ⟨pr2, pr3, pr43, pr365643901054207, trivial⟩ (by decide +kernel)⟩
theorem item94360936610951539 : PrimeCert.Good 11 94360936610951539 :=
  composite 151 (by decide +kernel)
theorem item94363923076588663 : PrimeCert.Good 11 94363923076588663 :=
  composite 19 (by decide +kernel)
theorem item94379100522856027 : PrimeCert.Good 11 94379100522856027 :=
  composite 31 (by decide +kernel)
theorem item94458747597869887 : PrimeCert.Good 11 94458747597869887 :=
  composite 47 (by decide +kernel)
theorem item94549544535904207 : PrimeCert.Good 11 94549544535904207 :=
  composite 3209 (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr108007 : Nat.Prime 108007 := 
  lucas 11 [2, 3, 47, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3888253 : Nat.Prime 3888253 := 
  lucas 5 [2, 2, 3, 3, 108007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr108007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr6779 : Nat.Prime 6779 := by norm_num
theorem pr8105596069 : Nat.Prime 8105596069 := 
  lucas 6 [2, 2, 3, 37, 2693, 6779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr2693, pr6779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94549824696232627 : PrimeCert.Good 11 94549824696232627 :=
  fun _ => ⟨8, by decide, by decide, success [3, 3888253, 8105596069] ⟨pr3, pr3888253, pr8105596069, trivial⟩ (by decide +kernel)⟩
theorem item94616019103997707 : PrimeCert.Good 11 94616019103997707 :=
  composite 40024594081 (by decide +kernel)
theorem item94633548313365223 : PrimeCert.Good 11 94633548313365223 :=
  composite 139 (by decide +kernel)
theorem item94683966097321339 : PrimeCert.Good 11 94683966097321339 :=
  composite 67 (by decide +kernel)
theorem item94756253061731227 : PrimeCert.Good 11 94756253061731227 :=
  composite 29 (by decide +kernel)
theorem item94794713730440683 : PrimeCert.Good 11 94794713730440683 :=
  composite 239 (by decide +kernel)
theorem item94842378664379431 : PrimeCert.Good 11 94842378664379431 :=
  composite 188801 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr36713 : Nat.Prime 36713 := 
  lucas 3 [2, 2, 2, 13, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37961243 : Nat.Prime 37961243 := 
  lucas 2 [2, 11, 47, 36713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr47, pr36713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1019813988310231 : Nat.Prime 1019813988310231 := 
  lucas 6 [2, 3, 5, 83, 10789, 37961243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr83, pr10789, pr37961243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94842700912851487 : PrimeCert.Good 11 94842700912851487 :=
  fun _ => ⟨2, by decide, by decide, success [3, 31, 1019813988310231] ⟨pr3, pr31, pr1019813988310231, trivial⟩ (by decide +kernel)⟩
theorem item94885422575787439 : PrimeCert.Good 11 94885422575787439 :=
  composite 1249 (by decide +kernel)
theorem item95006987962378027 : PrimeCert.Good 11 95006987962378027 :=
  composite 877 (by decide +kernel)
theorem item95008337796464107 : PrimeCert.Good 11 95008337796464107 :=
  composite 24749 (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr1596713 : Nat.Prime 1596713 := 
  lucas 3 [2, 2, 2, 13, 13, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr13, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr94826390000501 : Nat.Prime 94826390000501 := 
  lucas 2 [2, 2, 5, 5, 5, 41, 2897, 1596713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr41, pr2897, pr1596713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95016042780502003 : PrimeCert.Good 11 95016042780502003 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 167, 94826390000501] ⟨pr2, pr3, pr167, pr94826390000501, trivial⟩ (by decide +kernel)⟩
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr12289 : Nat.Prime 12289 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80050547 : Nat.Prime 80050547 := 
  lucas 2 [2, 3257, 12289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3257, pr12289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36503049433 : Nat.Prime 36503049433 := 
  lucas 10 [2, 2, 2, 3, 19, 80050547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr80050547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6334593186405089 : Nat.Prime 6334593186405089 := 
  lucas 6 [2, 2, 2, 2, 2, 11, 17, 29, 36503049433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr17, pr29, pr36503049433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95018897796076339 : PrimeCert.Good 11 95018897796076339 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 6334593186405089] ⟨pr3, pr5, pr6334593186405089, trivial⟩ (by decide +kernel)⟩
theorem item95083941710964931 : PrimeCert.Good 11 95083941710964931 :=
  composite 349 (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr4076641 : Nat.Prime 4076641 := 
  lucas 33 [2, 2, 2, 2, 2, 3, 3, 5, 19, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr19, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr16675409 : Nat.Prime 16675409 := 
  lucas 3 [2, 2, 2, 2, 463, 2251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr463, pr2251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95103538773615439 : PrimeCert.Good 11 95103538773615439 :=
  fun _ => ⟨3, by decide, by decide, success [1399, 4076641, 16675409] ⟨pr1399, pr4076641, pr16675409, trivial⟩ (by decide +kernel)⟩
theorem item95140144030116103 : PrimeCert.Good 11 95140144030116103 :=
  composite 97 (by decide +kernel)
theorem item95173479700876627 : PrimeCert.Good 11 95173479700876627 :=
  composite 43 (by decide +kernel)
theorem item95179490192055823 : PrimeCert.Good 11 95179490192055823 :=
  composite 743 (by decide +kernel)
theorem item95259131273380327 : PrimeCert.Good 11 95259131273380327 :=
  composite 11 (by decide +kernel)
theorem item95301133361792107 : PrimeCert.Good 11 95301133361792107 :=
  composite 743 (by decide +kernel)
theorem item95401204438013251 : PrimeCert.Good 11 95401204438013251 :=
  composite 19 (by decide +kernel)
theorem item95438459457278323 : PrimeCert.Good 11 95438459457278323 :=
  composite 2467 (by decide +kernel)
theorem item95474684029082551 : PrimeCert.Good 11 95474684029082551 :=
  composite 1279 (by decide +kernel)
theorem item95524520847251731 : PrimeCert.Good 11 95524520847251731 :=
  composite 17 (by decide +kernel)
theorem item95532292763855179 : PrimeCert.Good 11 95532292763855179 :=
  composite 23 (by decide +kernel)
theorem item95535481800463279 : PrimeCert.Good 11 95535481800463279 :=
  composite 223 (by decide +kernel)
theorem item95567828264603683 : PrimeCert.Good 11 95567828264603683 :=
  composite 107 (by decide +kernel)
theorem item95571663875739403 : PrimeCert.Good 11 95571663875739403 :=
  composite 11 (by decide +kernel)
theorem item95592604124479723 : PrimeCert.Good 11 95592604124479723 :=
  composite 157 (by decide +kernel)
theorem item95609851123512427 : PrimeCert.Good 11 95609851123512427 :=
  composite 13 (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr8807681 : Nat.Prime 8807681 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr63521 : Nat.Prime 63521 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293467021 : Nat.Prime 293467021 := 
  lucas 6 [2, 2, 3, 5, 7, 11, 63521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr63521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95636264484567139 : PrimeCert.Good 11 95636264484567139 :=
  fun _ => ⟨1, by decide, by decide, success [37, 8807681, 293467021] ⟨pr37, pr8807681, pr293467021, trivial⟩ (by decide +kernel)⟩
theorem item95682935840516287 : PrimeCert.Good 11 95682935840516287 :=
  composite 6709 (by decide +kernel)
theorem item95762983691353003 : PrimeCert.Good 11 95762983691353003 :=
  composite 69935573 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr8581 : Nat.Prime 8581 := by norm_num
theorem pr50593 : Nat.Prime 50593 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4553371 : Nat.Prime 4553371 := 
  lucas 2 [2, 3, 3, 5, 50593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr50593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95778713421755323 : PrimeCert.Good 11 95778713421755323 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 113, 1033, 8581, 4553371] ⟨pr3, pr7, pr113, pr1033, pr8581, pr4553371, trivial⟩ (by decide +kernel)⟩
theorem item95792493529088287 : PrimeCert.Good 11 95792493529088287 :=
  composite 5970557 (by decide +kernel)
theorem item95806306684761451 : PrimeCert.Good 11 95806306684761451 :=
  composite 1800641 (by decide +kernel)
theorem item95823071518515307 : PrimeCert.Good 11 95823071518515307 :=
  composite 2833 (by decide +kernel)
theorem item95840150870788927 : PrimeCert.Good 11 95840150870788927 :=
  composite 23 (by decide +kernel)
theorem item95845899688149139 : PrimeCert.Good 11 95845899688149139 :=
  composite 83 (by decide +kernel)
theorem item95853173504955703 : PrimeCert.Good 11 95853173504955703 :=
  composite 23 (by decide +kernel)
theorem item95871735043714879 : PrimeCert.Good 11 95871735043714879 :=
  composite 23 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr252641 : Nat.Prime 252641 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95890394374056223 : PrimeCert.Good 11 95890394374056223 :=
  fun _ => ⟨9, by decide, by decide, success [17, 53, 313, 1049, 1283, 252641] ⟨pr17, pr53, pr313, pr1049, pr1283, pr252641, trivial⟩ (by decide +kernel)⟩
theorem item95900636713783651 : PrimeCert.Good 11 95900636713783651 :=
  composite 53 (by decide +kernel)
def entries : List ℕ := [92826049212551383, 92896519076985103, 92968239377168107, 93035318168947039, 93039622317392731, 93054675833304487, 93128675207732287, 93145240299924583, 93178280724076087, 93182033220644383, 93242833348283539, 93248321017721083, 93253832829783907, 93284216684239723, 93327169393810879, 93347116086260131, 93418515000187927, 93430948585518727, 93510000069973351, 93515921349921907, 93532460020433683, 93550186125590839, 93588457042065031, 93640999701008635, 93855345269931907, 93888459757850731, 93902605131391531, 93939136383014539, 94087278917967679, 94093107392696623, 94097155778946223, 94102709745225427, 94149939184167283, 94284279824068483, 94290849970355383, 94336126471985407, 94360936610951539, 94363923076588663, 94379100522856027, 94458747597869887, 94549544535904207, 94549824696232627, 94616019103997707, 94633548313365223, 94683966097321339, 94756253061731227, 94794713730440683, 94842378664379431, 94842700912851487, 94885422575787439, 95006987962378027, 95008337796464107, 95016042780502003, 95018897796076339, 95083941710964931, 95103538773615439, 95140144030116103, 95173479700876627, 95179490192055823, 95259131273380327, 95301133361792107, 95401204438013251, 95438459457278323, 95474684029082551, 95524520847251731, 95532292763855179, 95535481800463279, 95567828264603683, 95571663875739403, 95592604124479723, 95609851123512427, 95636264484567139, 95682935840516287, 95762983691353003, 95778713421755323, 95792493529088287, 95806306684761451, 95823071518515307, 95840150870788927, 95845899688149139, 95853173504955703, 95871735043714879, 95890394374056223, 95900636713783651]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item92826049212551383 (
  cons item92896519076985103 (
  cons item92968239377168107 (
  cons item93035318168947039 (
  cons item93039622317392731 (
  cons item93054675833304487 (
  cons item93128675207732287 (
  cons item93145240299924583 (
  cons item93178280724076087 (
  cons item93182033220644383 (
  cons item93242833348283539 (
  cons item93248321017721083 (
  cons item93253832829783907 (
  cons item93284216684239723 (
  cons item93327169393810879 (
  cons item93347116086260131 (
  cons item93418515000187927 (
  cons item93430948585518727 (
  cons item93510000069973351 (
  cons item93515921349921907 (
  cons item93532460020433683 (
  cons item93550186125590839 (
  cons item93588457042065031 (
  cons item93640999701008635 (
  cons item93855345269931907 (
  cons item93888459757850731 (
  cons item93902605131391531 (
  cons item93939136383014539 (
  cons item94087278917967679 (
  cons item94093107392696623 (
  cons item94097155778946223 (
  cons item94102709745225427 (
  cons item94149939184167283 (
  cons item94284279824068483 (
  cons item94290849970355383 (
  cons item94336126471985407 (
  cons item94360936610951539 (
  cons item94363923076588663 (
  cons item94379100522856027 (
  cons item94458747597869887 (
  cons item94549544535904207 (
  cons item94549824696232627 (
  cons item94616019103997707 (
  cons item94633548313365223 (
  cons item94683966097321339 (
  cons item94756253061731227 (
  cons item94794713730440683 (
  cons item94842378664379431 (
  cons item94842700912851487 (
  cons item94885422575787439 (
  cons item95006987962378027 (
  cons item95008337796464107 (
  cons item95016042780502003 (
  cons item95018897796076339 (
  cons item95083941710964931 (
  cons item95103538773615439 (
  cons item95140144030116103 (
  cons item95173479700876627 (
  cons item95179490192055823 (
  cons item95259131273380327 (
  cons item95301133361792107 (
  cons item95401204438013251 (
  cons item95438459457278323 (
  cons item95474684029082551 (
  cons item95524520847251731 (
  cons item95532292763855179 (
  cons item95535481800463279 (
  cons item95567828264603683 (
  cons item95571663875739403 (
  cons item95592604124479723 (
  cons item95609851123512427 (
  cons item95636264484567139 (
  cons item95682935840516287 (
  cons item95762983691353003 (
  cons item95778713421755323 (
  cons item95792493529088287 (
  cons item95806306684761451 (
  cons item95823071518515307 (
  cons item95840150870788927 (
  cons item95845899688149139 (
  cons item95853173504955703 (
  cons item95871735043714879 (
  cons item95890394374056223 (
  cons item95900636713783651 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b29
