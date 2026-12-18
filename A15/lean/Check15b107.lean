import Extra
namespace Sieve.Check15b107
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr773147 : Nat.Prime 773147 := 
  lucas 2 [2, 11, 113, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr113, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7993 : Nat.Prime 7993 := by norm_num
theorem pr3079 : Nat.Prime 3079 := by norm_num
theorem pr1575068609 : Nat.Prime 1575068609 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 3079, 7993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3079, pr7993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1781582250679619341 : Extra.Classified 1781582250679619341 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11, 19, 773147, 1575068609] ⟨pr7, pr11, pr19, pr773147, pr1575068609, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr18181 : Nat.Prime 18181 := 
  lucas 2 [2, 2, 3, 3, 5, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr269527 : Nat.Prime 269527 := 
  lucas 23 [2, 3, 29, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45601916221423 : Nat.Prime 45601916221423 := 
  lucas 3 [2, 3, 3, 11, 47, 18181, 269527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr47, pr18181, pr269527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1782168487849432271 : Extra.Classified 1782168487849432271 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 1861, 45601916221423] ⟨pr3, pr7, pr1861, pr45601916221423, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr193751 : Nat.Prime 193751 := 
  lucas 29 [2, 5, 5, 5, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr3301 : Nat.Prime 3301 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr594054563 : Nat.Prime 594054563 := 
  lucas 2 [2, 17, 67, 79, 3301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr67, pr79, pr3301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1188109127 : Nat.Prime 1188109127 := 
  lucas 5 [2, 594054563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr594054563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1782417937536414623 : Extra.Classified 1782417937536414623 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 29, 89, 193751, 1188109127] ⟨pr3, pr29, pr89, pr193751, pr1188109127, trivial⟩ (by decide +kernel)⟩
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr158489 : Nat.Prime 158489 := 
  lucas 3 [2, 2, 2, 11, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr8431 : Nat.Prime 8431 := by norm_num
theorem pr2765369 : Nat.Prime 2765369 := 
  lucas 3 [2, 2, 2, 41, 8431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr8431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr4067009 : Nat.Prime 4067009 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 11, 53, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr53, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1782491012307653977 : Extra.Classified 1782491012307653977 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [158489, 2765369, 4067009] ⟨pr158489, pr2765369, pr4067009, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr23531 : Nat.Prime 23531 := 
  lucas 2 [2, 5, 13, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2942598613 : Nat.Prime 2942598613 := 
  lucas 2 [2, 2, 3, 17, 613, 23531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr613, pr23531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr63103 : Nat.Prime 63103 := 
  lucas 3 [2, 3, 13, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1009649 : Nat.Prime 1009649 := 
  lucas 3 [2, 2, 2, 2, 63103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr63103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20192981 : Nat.Prime 20192981 := 
  lucas 3 [2, 2, 5, 1009649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1009649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr356519027297612119 : Nat.Prime 356519027297612119 := 
  lucas 13 [2, 3, 20192981, 2942598613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20192981, pr2942598613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1782595136488061107 : Extra.Classified 1782595136488061107 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 356519027297612119] ⟨pr5, pr356519027297612119, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr124121 : Nat.Prime 124121 := 
  lucas 3 [2, 2, 2, 5, 29, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr29, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr248243 : Nat.Prime 248243 := 
  lucas 2 [2, 124121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr124121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr496487 : Nat.Prime 496487 := 
  lucas 5 [2, 248243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr248243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4397 : Nat.Prime 4397 := by norm_num
theorem pr923371 : Nat.Prime 923371 := 
  lucas 10 [2, 3, 5, 7, 4397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr4397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr162059 : Nat.Prime 162059 := 
  lucas 2 [2, 13, 23, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr23, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1296473 : Nat.Prime 1296473 := 
  lucas 3 [2, 2, 2, 162059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr162059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1783071849337179671 : Extra.Classified 1783071849337179671 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 496487, 923371, 1296473] ⟨pr3, pr496487, pr923371, pr1296473, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr4507 : Nat.Prime 4507 := by norm_num
theorem pr1389490073 : Nat.Prime 1389490073 := 
  lucas 3 [2, 2, 2, 89, 433, 4507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr433, pr4507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30138039683371 : Nat.Prime 30138039683371 := 
  lucas 3 [2, 3, 3, 5, 241, 1389490073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr241, pr1389490073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1783297946104745449 : Extra.Classified 1783297946104745449 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 79, 107, 30138039683371] ⟨pr7, pr79, pr107, pr30138039683371, trivial⟩ (by decide +kernel)⟩
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr66109 : Nat.Prime 66109 := 
  lucas 2 [2, 2, 3, 7, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661091 : Nat.Prime 661091 := 
  lucas 2 [2, 5, 66109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr66109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8089 : Nat.Prime 8089 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr4934291 : Nat.Prime 4934291 := 
  lucas 2 [2, 5, 61, 8089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr8089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8821 : Nat.Prime 8821 := by norm_num
theorem pr87050761823 : Nat.Prime 87050761823 := 
  lucas 5 [2, 8821, 4934291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8821, pr4934291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1784002730714195699 : Extra.Classified 1784002730714195699 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [31, 661091, 87050761823] ⟨pr31, pr661091, pr87050761823, trivial⟩ (by decide +kernel)⟩
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr127867 : Nat.Prime 127867 := 
  lucas 2 [2, 3, 101, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr101, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr58237 : Nat.Prime 58237 := 
  lucas 15 [2, 2, 3, 23, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5840239309 : Nat.Prime 5840239309 := 
  lucas 2 [2, 2, 3, 61, 137, 58237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr61, pr137, pr58237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1784042798660404283 : Extra.Classified 1784042798660404283 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2389, 127867, 5840239309] ⟨pr2389, pr127867, pr5840239309, trivial⟩ (by decide +kernel)⟩
theorem pr7321 : Nat.Prime 7321 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr13879 : Nat.Prime 13879 := 
  lucas 6 [2, 3, 3, 3, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2081851 : Nat.Prime 2081851 := 
  lucas 7 [2, 3, 5, 5, 13879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr16703 : Nat.Prime 16703 := 
  lucas 5 [2, 7, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39018209 : Nat.Prime 39018209 := 
  lucas 3 [2, 2, 2, 2, 2, 73, 16703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr73, pr16703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1784056629742179241 : Extra.Classified 1784056629742179241 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7321, 2081851, 39018209] ⟨pr3, pr7321, pr2081851, pr39018209, trivial⟩ (by decide +kernel)⟩
theorem pr77041 : Nat.Prime 77041 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1232657 : Nat.Prime 1232657 := 
  lucas 3 [2, 2, 2, 2, 77041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr77041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83820677 : Nat.Prime 83820677 := 
  lucas 2 [2, 2, 17, 1232657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr1232657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr16829 : Nat.Prime 16829 := 
  lucas 2 [2, 2, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2128733869 : Nat.Prime 2128733869 := 
  lucas 2 [2, 2, 3, 83, 127, 16829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr83, pr127, pr16829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr356863828104818627 : Nat.Prime 356863828104818627 := 
  lucas 2 [2, 83820677, 2128733869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83820677, pr2128733869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1784319140524093139 : Extra.Classified 1784319140524093139 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 356863828104818627] ⟨pr5, pr356863828104818627, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr6020269 : Nat.Prime 6020269 := 
  lucas 2 [2, 2, 3, 367, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr367, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20720260830751 : Nat.Prime 20720260830751 := 
  lucas 6 [2, 3, 5, 5, 5, 13, 353, 6020269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr13, pr353, pr6020269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1785029750308368155 : Extra.Classified 1785029750308368155 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 31, 397, 20720260830751] ⟨pr7, pr31, pr397, pr20720260830751, trivial⟩ (by decide +kernel)⟩
theorem pr10273 : Nat.Prime 10273 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr472559 : Nat.Prime 472559 := 
  lucas 17 [2, 23, 10273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr10273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8506063 : Nat.Prime 8506063 := 
  lucas 3 [2, 3, 3, 472559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr472559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr12497951 : Nat.Prime 12497951 := 
  lucas 7 [2, 5, 5, 43, 5813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr43, pr5813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24995903 : Nat.Prime 24995903 := 
  lucas 5 [2, 12497951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12497951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41993117041 : Nat.Prime 41993117041 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 7, 24995903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr24995903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1785980495585597917 : Extra.Classified 1785980495585597917 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 8506063, 41993117041] ⟨pr5, pr8506063, pr41993117041, trivial⟩ (by decide +kernel)⟩
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1461797 : Nat.Prime 1461797 := 
  lucas 2 [2, 2, 7, 17, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr8237678249277259 : Nat.Prime 8237678249277259 := 
  lucas 2 [2, 3, 73, 3011, 4273, 1461797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr3011, pr4273, pr1461797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1787576180093165459 : Extra.Classified 1787576180093165459 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 31, 8237678249277259] ⟨pr7, pr31, pr8237678249277259, trivial⟩ (by decide +kernel)⟩
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr358877 : Nat.Prime 358877 := 
  lucas 2 [2, 2, 7, 7, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6459787 : Nat.Prime 6459787 := 
  lucas 2 [2, 3, 3, 358877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr358877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr2256841 : Nat.Prime 2256841 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276751898149 : Nat.Prime 276751898149 := 
  lucas 6 [2, 2, 3, 11, 929, 2256841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr929, pr2256841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1787758313888235287 : Extra.Classified 1787758313888235287 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [6459787, 276751898149] ⟨pr6459787, pr276751898149, trivial⟩ (by decide +kernel)⟩
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr2687 : Nat.Prime 2687 := by norm_num
theorem pr161221 : Nat.Prime 161221 := 
  lucas 2 [2, 2, 3, 5, 2687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr2687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr171819517 : Nat.Prime 171819517 := 
  lucas 2 [2, 2, 3, 11, 11, 73, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr73, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1788010918566038707 : Extra.Classified 1788010918566038707 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 9221, 161221, 171819517] ⟨pr7, pr9221, pr161221, pr171819517, trivial⟩ (by decide +kernel)⟩
theorem pr158449 : Nat.Prime 158449 := 
  lucas 19 [2, 2, 2, 2, 3, 3301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr633797 : Nat.Prime 633797 := 
  lucas 2 [2, 2, 158449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr158449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr446193089 : Nat.Prime 446193089 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 11, 633797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr633797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145771 : Nat.Prime 145771 := 
  lucas 2 [2, 3, 5, 43, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr43, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr55684523 : Nat.Prime 55684523 := 
  lucas 2 [2, 191, 145771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr191, pr145771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1336428553 : Nat.Prime 1336428553 := 
  lucas 5 [2, 2, 2, 3, 55684523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr55684523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1788915552872610667 : Extra.Classified 1788915552872610667 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 446193089, 1336428553] ⟨pr3, pr446193089, pr1336428553, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr55609 : Nat.Prime 55609 := 
  lucas 13 [2, 2, 2, 3, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr667309 : Nat.Prime 667309 := 
  lucas 2 [2, 2, 3, 55609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr55609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2669237 : Nat.Prime 2669237 := 
  lucas 2 [2, 2, 667309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr667309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr411195959851 : Nat.Prime 411195959851 := 
  lucas 3 [2, 3, 5, 5, 13, 79, 2669237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13, pr79, pr2669237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236848872874177 : Nat.Prime 236848872874177 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 411195959851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr411195959851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1788919536818658883 : Extra.Classified 1788919536818658883 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 13, 83, 236848872874177] ⟨pr7, pr13, pr83, pr236848872874177, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5701 : Nat.Prime 5701 := by norm_num
theorem pr159629 : Nat.Prime 159629 := 
  lucas 3 [2, 2, 7, 5701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr5701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr2384497 : Nat.Prime 2384497 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 29, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr29, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1789049746413897241 : Extra.Classified 1789049746413897241 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [373, 12601, 159629, 2384497] ⟨pr373, pr12601, pr159629, pr2384497, trivial⟩ (by decide +kernel)⟩
theorem pr47917 : Nat.Prime 47917 := 
  lucas 5 [2, 2, 3, 3, 11, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287503 : Nat.Prime 287503 := 
  lucas 3 [2, 3, 47917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr37517 : Nat.Prime 37517 := 
  lucas 2 [2, 2, 83, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr83, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6223364455163 : Nat.Prime 6223364455163 := 
  lucas 2 [2, 31, 43, 43, 1447, 37517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr43, pr43, pr1447, pr37517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1789235950952728021 : Extra.Classified 1789235950952728021 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [287503, 6223364455163] ⟨pr287503, pr6223364455163, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr17599 : Nat.Prime 17599 := 
  lucas 6 [2, 3, 7, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr316783 : Nat.Prime 316783 := 
  lucas 3 [2, 3, 3, 17599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr17231 : Nat.Prime 17231 := 
  lucas 13 [2, 5, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1437582331 : Nat.Prime 1437582331 := 
  lucas 14 [2, 3, 3, 3, 3, 5, 103, 17231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr103, pr17231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376646570723 : Nat.Prime 376646570723 := 
  lucas 2 [2, 131, 1437582331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr131, pr1437582331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1789728459200161699 : Extra.Classified 1789728459200161699 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 316783, 376646570723] ⟨pr3, pr5, pr316783, pr376646570723, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr14923 : Nat.Prime 14923 := 
  lucas 2 [2, 3, 3, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61393223 : Nat.Prime 61393223 := 
  lucas 5 [2, 11, 11, 17, 14923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr17, pr14923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859505123 : Nat.Prime 859505123 := 
  lucas 2 [2, 7, 61393223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61393223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190810137307 : Nat.Prime 190810137307 := 
  lucas 31 [2, 3, 37, 859505123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr859505123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117920664855727 : Nat.Prime 117920664855727 := 
  lucas 3 [2, 3, 103, 190810137307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr190810137307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1791332819823357049 : Extra.Classified 1791332819823357049 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [11, 1381, 117920664855727] ⟨pr11, pr1381, pr117920664855727, trivial⟩ (by decide +kernel)⟩
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr405959 : Nat.Prime 405959 := 
  lucas 7 [2, 7, 107, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr107, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr615378633577 : Nat.Prime 615378633577 := 
  lucas 10 [2, 2, 2, 3, 7, 7, 1289, 405959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr1289, pr405959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1791916735462431517 : Extra.Classified 1791916735462431517 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 311, 3121, 615378633577] ⟨pr3, pr311, pr3121, pr615378633577, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr46811 : Nat.Prime 46811 := 
  lucas 2 [2, 5, 31, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78167 : Nat.Prime 78167 := 
  lucas 5 [2, 11, 11, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15731 : Nat.Prime 15731 := 
  lucas 2 [2, 5, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr471931 : Nat.Prime 471931 := 
  lucas 3 [2, 3, 5, 15731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr15731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr163288127 : Nat.Prime 163288127 := 
  lucas 5 [2, 173, 471931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr173, pr471931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1792450723978309529 : Extra.Classified 1792450723978309529 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 46811, 78167, 163288127] ⟨pr3, pr46811, pr78167, pr163288127, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1781582250679619341, 1782168487849432271, 1782417937536414623, 1782491012307653977, 1782595136488061107, 1783071849337179671, 1783297946104745449, 1784002730714195699, 1784042798660404283, 1784056629742179241, 1784319140524093139, 1785029750308368155, 1785980495585597917, 1787576180093165459, 1787758313888235287, 1788010918566038707, 1788915552872610667, 1788919536818658883, 1789049746413897241, 1789235950952728021, 1789728459200161699, 1791332819823357049, 1791916735462431517, 1792450723978309529]
theorem checked : Safe Extra.Classified entries :=
  cons item1781582250679619341 (
  cons item1782168487849432271 (
  cons item1782417937536414623 (
  cons item1782491012307653977 (
  cons item1782595136488061107 (
  cons item1783071849337179671 (
  cons item1783297946104745449 (
  cons item1784002730714195699 (
  cons item1784042798660404283 (
  cons item1784056629742179241 (
  cons item1784319140524093139 (
  cons item1785029750308368155 (
  cons item1785980495585597917 (
  cons item1787576180093165459 (
  cons item1787758313888235287 (
  cons item1788010918566038707 (
  cons item1788915552872610667 (
  cons item1788919536818658883 (
  cons item1789049746413897241 (
  cons item1789235950952728021 (
  cons item1789728459200161699 (
  cons item1791332819823357049 (
  cons item1791916735462431517 (
  cons item1792450723978309529 (nil))))))))))))))))))))))))
end Sieve.Check15b107
