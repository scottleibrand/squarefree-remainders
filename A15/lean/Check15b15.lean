import Extra
namespace Sieve.Check15b15
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1089397 : Nat.Prime 1089397 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16730959127 : Nat.Prime 16730959127 := 
  lucas 5 [2, 7, 1097, 1089397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1097, pr1089397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr4751592392069 : Nat.Prime 4751592392069 := 
  lucas 3 [2, 2, 71, 16730959127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr16730959127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr209070065251037 : Nat.Prime 209070065251037 := 
  lucas 2 [2, 2, 11, 4751592392069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr4751592392069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item428802703829893271 : Extra.Classified 428802703829893271 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 293, 209070065251037] ⟨pr7, pr293, pr209070065251037, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr43781 : Nat.Prime 43781 := 
  lucas 2 [2, 2, 5, 11, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350249 : Nat.Prime 350249 := 
  lucas 3 [2, 2, 2, 43781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr88963247 : Nat.Prime 88963247 := 
  lucas 5 [2, 127, 350249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr350249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1245485459 : Nat.Prime 1245485459 := 
  lucas 2 [2, 7, 88963247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr88963247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2490970919 : Nat.Prime 2490970919 := 
  lucas 13 [2, 1245485459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1245485459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr429750597879040271 : Nat.Prime 429750597879040271 := 
  lucas 11 [2, 5, 7, 643, 3833, 2490970919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr643, pr3833, pr2490970919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item429750597879040783 : Extra.Classified 429750597879040783 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [429750597879040271] ⟨pr429750597879040271, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr8117 : Nat.Prime 8117 := by norm_num
theorem pr186125021768863 : Nat.Prime 186125021768863 := 
  lucas 3 [2, 3, 3, 11, 17, 47, 193, 751, 8117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr17, pr47, pr193, pr751, pr8117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28663253352404903 : Nat.Prime 28663253352404903 := 
  lucas 5 [2, 7, 11, 186125021768863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr186125021768863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item429948800286077641 : Extra.Classified 429948800286077641 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 28663253352404903] ⟨pr3, pr5, pr28663253352404903, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr994813 : Nat.Prime 994813 := 
  lucas 14 [2, 2, 3, 7, 13, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149221951 : Nat.Prime 149221951 := 
  lucas 12 [2, 3, 5, 5, 994813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr994813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr466650168050123 : Nat.Prime 466650168050123 := 
  lucas 2 [2, 7, 139, 1607, 149221951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr139, pr1607, pr149221951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr933300336100247 : Nat.Prime 933300336100247 := 
  lucas 5 [2, 466650168050123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr466650168050123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item430251454942213871 : Extra.Classified 430251454942213871 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [461, 933300336100247] ⟨pr461, pr933300336100247, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr6053 : Nat.Prime 6053 := by norm_num
theorem pr36319 : Nat.Prime 36319 := 
  lucas 6 [2, 3, 6053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr637365191 : Nat.Prime 637365191 := 
  lucas 11 [2, 5, 7, 11, 17, 23, 29, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr17, pr23, pr29, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item432482797226765891 : Extra.Classified 432482797226765891 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 17, 157, 36319, 637365191] ⟨pr7, pr17, pr157, pr36319, pr637365191, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr14009 : Nat.Prime 14009 := 
  lucas 3 [2, 2, 2, 17, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28019 : Nat.Prime 28019 := 
  lucas 2 [2, 14009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr9307261 : Nat.Prime 9307261 := 
  lucas 2 [2, 2, 3, 3, 5, 29, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr29, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35832954851 : Nat.Prime 35832954851 := 
  lucas 10 [2, 5, 5, 7, 11, 9307261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr11, pr9307261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item432725535209142967 : Extra.Classified 432725535209142967 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [431, 28019, 35832954851] ⟨pr431, pr28019, pr35832954851, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr9371 : Nat.Prime 9371 := by norm_num
theorem pr18743 : Nat.Prime 18743 := 
  lucas 5 [2, 9371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8539 : Nat.Prime 8539 := by norm_num
theorem pr34157 : Nat.Prime 34157 := 
  lucas 2 [2, 2, 8539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3962213 : Nat.Prime 3962213 := 
  lucas 2 [2, 2, 29, 34157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr34157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5647 : Nat.Prime 5647 := by norm_num
theorem pr178996934489 : Nat.Prime 178996934489 := 
  lucas 3 [2, 2, 2, 5647, 3962213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5647, pr3962213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item432787201063425191 : Extra.Classified 432787201063425191 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 43, 18743, 178996934489] ⟨pr3, pr43, pr18743, pr178996934489, trivial⟩ (by decide +kernel)⟩
theorem pr5573 : Nat.Prime 5573 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr124301 : Nat.Prime 124301 := 
  lucas 2 [2, 2, 5, 5, 11, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr796373 : Nat.Prime 796373 := 
  lucas 2 [2, 2, 89, 2237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89, pr2237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item433061773152121829 : Extra.Classified 433061773152121829 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 157, 5573, 124301, 796373] ⟨pr5, pr157, pr5573, pr124301, pr796373, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr55823 : Nat.Prime 55823 := 
  lucas 5 [2, 13, 19, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2309 : Nat.Prime 2309 := by norm_num
theorem pr669611 : Nat.Prime 669611 := 
  lucas 6 [2, 5, 29, 2309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr2309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1339223 : Nat.Prime 1339223 := 
  lucas 5 [2, 669611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr669611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20530288591 : Nat.Prime 20530288591 := 
  lucas 3 [2, 3, 5, 7, 73, 1339223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr73, pr1339223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr369545194639 : Nat.Prime 369545194639 := 
  lucas 3 [2, 3, 3, 20530288591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr20530288591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item433211549406990853 : Extra.Classified 433211549406990853 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 55823, 369545194639] ⟨pr3, pr7, pr55823, pr369545194639, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr1250273 : Nat.Prime 1250273 := 
  lucas 3 [2, 2, 2, 2, 2, 89, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr89, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr56591 : Nat.Prime 56591 := 
  lucas 19 [2, 5, 5659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5093191 : Nat.Prime 5093191 := 
  lucas 3 [2, 3, 3, 5, 56591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr56591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8250969421 : Nat.Prime 8250969421 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 5093191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr5093191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20631928581803867 : Nat.Prime 20631928581803867 := 
  lucas 2 [2, 1250273, 8250969421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1250273, pr8250969421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item433270500217881223 : Extra.Classified 433270500217881223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 20631928581803867] ⟨pr3, pr7, pr20631928581803867, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr58363 : Nat.Prime 58363 := 
  lucas 2 [2, 3, 71, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350179 : Nat.Prime 350179 := 
  lucas 3 [2, 3, 58363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr58363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr1066687 : Nat.Prime 1066687 := 
  lucas 3 [2, 3, 139, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29867237 : Nat.Prime 29867237 := 
  lucas 2 [2, 2, 7, 1066687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1066687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item434702395583744341 : Extra.Classified 434702395583744341 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [89, 467, 350179, 29867237] ⟨pr89, pr467, pr350179, pr29867237, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr94933 : Nat.Prime 94933 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr491201 : Nat.Prime 491201 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 5, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr3910942363 : Nat.Prime 3910942363 := 
  lucas 2 [2, 3, 1327, 491201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1327, pr491201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item434765942366962133 : Extra.Classified 434765942366962133 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1171, 94933, 3910942363] ⟨pr1171, pr94933, pr3910942363, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr172030069 : Nat.Prime 172030069 := 
  lucas 17 [2, 2, 3, 3, 3, 3, 7, 101, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr101, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr1881463 : Nat.Prime 1881463 := 
  lucas 3 [2, 3, 11, 29, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20714765421500609 : Nat.Prime 20714765421500609 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1881463, 172030069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1881463, pr172030069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item435010073851512821 : Extra.Classified 435010073851512821 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 20714765421500609] ⟨pr3, pr7, pr20714765421500609, trivial⟩ (by decide +kernel)⟩
theorem pr5419 : Nat.Prime 5419 := by norm_num
theorem pr17837 : Nat.Prime 17837 := 
  lucas 2 [2, 2, 7, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142697 : Nat.Prime 142697 := 
  lucas 3 [2, 2, 2, 17837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6637 : Nat.Prime 6637 := by norm_num
theorem pr1894159979 : Nat.Prime 1894159979 := 
  lucas 2 [2, 6637, 142697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6637, pr142697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item435079366182882299 : Extra.Classified 435079366182882299 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 71, 199, 5419, 1894159979] ⟨pr3, pr71, pr199, pr5419, pr1894159979, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr28957777 : Nat.Prime 28957777 := 
  lucas 5 [2, 2, 2, 2, 3, 29, 71, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr29, pr71, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr868733311 : Nat.Prime 868733311 := 
  lucas 3 [2, 3, 5, 28957777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr28957777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4145301728232883 : Nat.Prime 4145301728232883 := 
  lucas 3 [2, 3, 7, 17, 41, 163, 868733311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr41, pr163, pr868733311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item435256681464452779 : Extra.Classified 435256681464452779 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 4145301728232883] ⟨pr3, pr5, pr7, pr4145301728232883, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr27431 : Nat.Prime 27431 := 
  lucas 17 [2, 5, 13, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46957 : Nat.Prime 46957 := 
  lucas 5 [2, 2, 3, 7, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6386153 : Nat.Prime 6386153 := 
  lucas 3 [2, 2, 2, 17, 46957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr46957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item435475163370063107 : Extra.Classified 435475163370063107 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 79, 617, 27431, 6386153] ⟨pr3, pr17, pr79, pr617, pr27431, pr6386153, trivial⟩ (by decide +kernel)⟩
theorem pr9397 : Nat.Prime 9397 := by norm_num
theorem pr93971 : Nat.Prime 93971 := 
  lucas 2 [2, 5, 9397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr9397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr34483 : Nat.Prime 34483 := 
  lucas 2 [2, 3, 7, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr36137 : Nat.Prime 36137 := 
  lucas 3 [2, 2, 2, 4517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr505919 : Nat.Prime 505919 := 
  lucas 13 [2, 7, 36137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr36137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4640530897283 : Nat.Prime 4640530897283 := 
  lucas 2 [2, 7, 19, 34483, 505919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr34483, pr505919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item436075328948580857 : Extra.Classified 436075328948580857 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [93971, 4640530897283] ⟨pr93971, pr4640530897283, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr12973 : Nat.Prime 12973 := 
  lucas 14 [2, 2, 3, 23, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51893 : Nat.Prime 51893 := 
  lucas 2 [2, 2, 12973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103787 : Nat.Prime 103787 := 
  lucas 2 [2, 51893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr51893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51682895419601 : Nat.Prime 51682895419601 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 17, 67, 1093, 103787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr17, pr67, pr1093, pr103787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4219 : Nat.Prime 4219 := by norm_num
theorem pr436100271550593239 : Nat.Prime 436100271550593239 := 
  lucas 7 [2, 4219, 51682895419601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4219, pr51682895419601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item436100271550593241 : Extra.Classified 436100271550593241 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [436100271550593239] ⟨pr436100271550593239, trivial⟩ (by decide +kernel)⟩
theorem pr5443 : Nat.Prime 5443 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr260587 : Nat.Prime 260587 := 
  lucas 2 [2, 3, 3, 31, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2605871 : Nat.Prime 2605871 := 
  lucas 7 [2, 5, 260587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr260587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr15737 : Nat.Prime 15737 := 
  lucas 3 [2, 2, 2, 7, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr10291999 : Nat.Prime 10291999 := 
  lucas 3 [2, 3, 109, 15737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr15737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item437937603165962489 : Extra.Classified 437937603165962489 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5443, 2605871, 10291999] ⟨pr3, pr5443, pr2605871, pr10291999, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr4153 : Nat.Prime 4153 := by norm_num
theorem pr53515559 : Nat.Prime 53515559 := 
  lucas 11 [2, 17, 379, 4153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr379, pr4153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr39581 : Nat.Prime 39581 := 
  lucas 2 [2, 2, 5, 1979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr389793689 : Nat.Prime 389793689 := 
  lucas 3 [2, 2, 2, 1231, 39581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1231, pr39581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item438060570391650683 : Extra.Classified 438060570391650683 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 53515559, 389793689] ⟨pr3, pr7, pr53515559, pr389793689, trivial⟩ (by decide +kernel)⟩
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr4759 : Nat.Prime 4759 := by norm_num
theorem pr47591 : Nat.Prime 47591 := 
  lucas 11 [2, 5, 4759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr222163 : Nat.Prime 222163 := 
  lucas 2 [2, 3, 61, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2368342890593 : Nat.Prime 2368342890593 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 47591, 222163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr47591, pr222163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item438894199456022983 : Extra.Classified 438894199456022983 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 17, 991, 2368342890593] ⟨pr11, pr17, pr991, pr2368342890593, trivial⟩ (by decide +kernel)⟩
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr71899 : Nat.Prime 71899 := 
  lucas 2 [2, 3, 23, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2469812902457 : Nat.Prime 2469812902457 := 
  lucas 3 [2, 2, 2, 23, 23, 8117, 71899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr23, pr8117, pr71899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item438917860334340857 : Extra.Classified 438917860334340857 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [71, 2503, 2469812902457] ⟨pr71, pr2503, pr2469812902457, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr536773 : Nat.Prime 536773 := 
  lucas 2 [2, 2, 3, 41, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr132331 : Nat.Prime 132331 := 
  lucas 11 [2, 3, 5, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90249743 : Nat.Prime 90249743 := 
  lucas 5 [2, 11, 31, 132331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr31, pr132331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item439819674092698783 : Extra.Classified 439819674092698783 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 1297, 536773, 90249743] ⟨pr7, pr1297, pr536773, pr90249743, trivial⟩ (by decide +kernel)⟩
theorem pr4889 : Nat.Prime 4889 := by norm_num
theorem pr39113 : Nat.Prime 39113 := 
  lucas 3 [2, 2, 2, 4889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr13297 : Nat.Prime 13297 := 
  lucas 5 [2, 2, 2, 2, 3, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53189 : Nat.Prime 53189 := 
  lucas 2 [2, 2, 13297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19183 : Nat.Prime 19183 := 
  lucas 3 [2, 3, 23, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr10090259 : Nat.Prime 10090259 := 
  lucas 2 [2, 263, 19183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr263, pr19183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item440823320928930739 : Extra.Classified 440823320928930739 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 39113, 53189, 10090259] ⟨pr3, pr7, pr39113, pr53189, pr10090259, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [428802703829893271, 429750597879040783, 429948800286077641, 430251454942213871, 432482797226765891, 432725535209142967, 432787201063425191, 433061773152121829, 433211549406990853, 433270500217881223, 434702395583744341, 434765942366962133, 435010073851512821, 435079366182882299, 435256681464452779, 435475163370063107, 436075328948580857, 436100271550593241, 437937603165962489, 438060570391650683, 438894199456022983, 438917860334340857, 439819674092698783, 440823320928930739]
theorem checked : Safe Extra.Classified entries :=
  cons item428802703829893271 (
  cons item429750597879040783 (
  cons item429948800286077641 (
  cons item430251454942213871 (
  cons item432482797226765891 (
  cons item432725535209142967 (
  cons item432787201063425191 (
  cons item433061773152121829 (
  cons item433211549406990853 (
  cons item433270500217881223 (
  cons item434702395583744341 (
  cons item434765942366962133 (
  cons item435010073851512821 (
  cons item435079366182882299 (
  cons item435256681464452779 (
  cons item435475163370063107 (
  cons item436075328948580857 (
  cons item436100271550593241 (
  cons item437937603165962489 (
  cons item438060570391650683 (
  cons item438894199456022983 (
  cons item438917860334340857 (
  cons item439819674092698783 (
  cons item440823320928930739 (nil))))))))))))))))))))))))
end Sieve.Check15b15
