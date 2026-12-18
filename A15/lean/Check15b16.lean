import Extra
namespace Sieve.Check15b16
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr62137 : Nat.Prime 62137 := 
  lucas 7 [2, 2, 2, 3, 3, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr317029 : Nat.Prime 317029 := 
  lucas 2 [2, 2, 3, 29, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24383968507 : Nat.Prime 24383968507 := 
  lucas 3 [2, 3, 3, 4273, 317029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4273, pr317029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item440907675475764617 : Extra.Classified 440907675475764617 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 97, 62137, 24383968507] ⟨pr3, pr97, pr62137, pr24383968507, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr160357 : Nat.Prime 160357 := 
  lucas 2 [2, 2, 3, 7, 23, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr23, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr14633107993813 : Nat.Prime 14633107993813 := 
  lucas 2 [2, 2, 3, 7, 11, 61, 1619, 160357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr61, pr1619, pr160357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr585324319752521 : Nat.Prime 585324319752521 := 
  lucas 3 [2, 2, 2, 5, 14633107993813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr14633107993813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr442505185732905877 : Nat.Prime 442505185732905877 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 585324319752521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr585324319752521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item442505185732905941 : Extra.Classified 442505185732905941 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [442505185732905877] ⟨pr442505185732905877, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr3299 : Nat.Prime 3299 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr42901 : Nat.Prime 42901 := 
  lucas 6 [2, 2, 3, 5, 5, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr32690563 : Nat.Prime 32690563 := 
  lucas 2 [2, 3, 127, 42901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr127, pr42901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2288339411 : Nat.Prime 2288339411 := 
  lucas 2 [2, 5, 7, 32690563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr32690563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item442724694036955409 : Extra.Classified 442724694036955409 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 37, 317, 3299, 2288339411] ⟨pr5, pr37, pr317, pr3299, pr2288339411, trivial⟩ (by decide +kernel)⟩
theorem pr6449 : Nat.Prime 6449 := by norm_num
theorem pr9227 : Nat.Prime 9227 := by norm_num
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr201139 : Nat.Prime 201139 := 
  lucas 2 [2, 3, 7, 4789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr4789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr207173171 : Nat.Prime 207173171 := 
  lucas 2 [2, 5, 103, 201139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr103, pr201139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2486078053 : Nat.Prime 2486078053 := 
  lucas 2 [2, 2, 3, 207173171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr207173171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item443801649347264821 : Extra.Classified 443801649347264821 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 6449, 9227, 2486078053] ⟨pr3, pr6449, pr9227, pr2486078053, trivial⟩ (by decide +kernel)⟩
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr13757 : Nat.Prime 13757 := 
  lucas 2 [2, 2, 19, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1595813 : Nat.Prime 1595813 := 
  lucas 2 [2, 2, 29, 13757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr13757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr210630491 : Nat.Prime 210630491 := 
  lucas 2 [2, 5, 7, 1483, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1483, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item444023602844855807 : Extra.Classified 444023602844855807 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1321, 1595813, 210630491] ⟨pr1321, pr1595813, pr210630491, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr6427 : Nat.Prime 6427 := by norm_num
theorem pr17497481 : Nat.Prime 17497481 := 
  lucas 6 [2, 2, 2, 5, 7, 11, 13, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr13, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item444792259376629823 : Extra.Classified 444792259376629823 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 7, 139, 271, 6427, 17497481] ⟨pr3, pr5, pr7, pr139, pr271, pr6427, pr17497481, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr4349 : Nat.Prime 4349 := by norm_num
theorem pr139169 : Nat.Prime 139169 := 
  lucas 3 [2, 2, 2, 2, 2, 4349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr4349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34095291649 : Nat.Prime 34095291649 := 
  lucas 19 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 29, 139169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr29, pr139169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26389755736327 : Nat.Prime 26389755736327 := 
  lucas 3 [2, 3, 3, 43, 34095291649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr34095291649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item444957671470210571 : Extra.Classified 444957671470210571 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [13, 1297, 26389755736327] ⟨pr13, pr1297, pr26389755736327, trivial⟩ (by decide +kernel)⟩
theorem pr2129401 : Nat.Prime 2129401 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr868787 : Nat.Prime 868787 := 
  lucas 2 [2, 337, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr337, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr40087 : Nat.Prime 40087 := 
  lucas 3 [2, 3, 3, 17, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69654128939 : Nat.Prime 69654128939 := 
  lucas 2 [2, 40087, 868787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40087, pr868787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item444964715450507641 : Extra.Classified 444964715450507641 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 2129401, 69654128939] ⟨pr3, pr2129401, pr69654128939, trivial⟩ (by decide +kernel)⟩
theorem pr21601 : Nat.Prime 21601 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr16451 : Nat.Prime 16451 := 
  lucas 7 [2, 5, 5, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19900050857 : Nat.Prime 19900050857 := 
  lucas 6 [2, 2, 2, 7, 16451, 21601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr16451, pr21601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr63589179709881797 : Nat.Prime 63589179709881797 := 
  lucas 2 [2, 2, 491, 1627, 19900050857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr491, pr1627, pr19900050857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item445124257969174627 : Extra.Classified 445124257969174627 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 63589179709881797] ⟨pr7, pr63589179709881797, trivial⟩ (by decide +kernel)⟩
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr13177 : Nat.Prime 13177 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52709 : Nat.Prime 52709 := 
  lucas 2 [2, 2, 13177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr16741 : Nat.Prime 16741 := 
  lucas 6 [2, 2, 3, 3, 3, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7119813373 : Nat.Prime 7119813373 := 
  lucas 14 [2, 2, 3, 7, 61, 83, 16741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr61, pr83, pr16741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item445455274532941523 : Extra.Classified 445455274532941523 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1187, 52709, 7119813373] ⟨pr1187, pr52709, pr7119813373, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr37889 : Nat.Prime 37889 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3031121 : Nat.Prime 3031121 := 
  lucas 3 [2, 2, 2, 2, 5, 37889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr37889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1834193 : Nat.Prime 1834193 := 
  lucas 5 [2, 2, 2, 2, 29, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36683861 : Nat.Prime 36683861 := 
  lucas 2 [2, 2, 5, 1834193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1834193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item445996011188546039 : Extra.Classified 445996011188546039 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 191, 3031121, 36683861] ⟨pr3, pr7, pr191, pr3031121, pr36683861, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr4657 : Nat.Prime 4657 := by norm_num
theorem pr27943 : Nat.Prime 27943 := 
  lucas 5 [2, 3, 4657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23669 : Nat.Prime 23669 := 
  lucas 2 [2, 2, 61, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47339 : Nat.Prime 47339 := 
  lucas 2 [2, 23669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item446457791068557599 : Extra.Classified 446457791068557599 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 83, 509, 2663, 27943, 47339] ⟨pr3, pr83, pr509, pr2663, pr27943, pr47339, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr4177 : Nat.Prime 4177 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1779403 : Nat.Prime 1779403 := 
  lucas 3 [2, 3, 71, 4177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr4177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr4086559 : Nat.Prime 4086559 := 
  lucas 6 [2, 3, 3, 3, 7, 19, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr19, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2345684867 : Nat.Prime 2345684867 := 
  lucas 2 [2, 7, 41, 4086559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr4086559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item446609299765201931 : Extra.Classified 446609299765201931 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [107, 1779403, 2345684867] ⟨pr107, pr1779403, pr2345684867, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1430291 : Nat.Prime 1430291 := 
  lucas 6 [2, 5, 281, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr281, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3392115323167 : Nat.Prime 3392115323167 := 
  lucas 3 [2, 3, 3, 3, 37, 1187, 1430291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr37, pr1187, pr1430291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item447016349402270939 : Extra.Classified 447016349402270939 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 13, 31, 109, 3392115323167] ⟨pr3, pr13, pr31, pr109, pr3392115323167, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr10151 : Nat.Prime 10151 := 
  lucas 7 [2, 5, 5, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr28429 : Nat.Prime 28429 := 
  lucas 2 [2, 2, 3, 23, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18994893209 : Nat.Prime 18994893209 := 
  lucas 3 [2, 2, 2, 47, 1777, 28429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr1777, pr28429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item447142996276812337 : Extra.Classified 447142996276812337 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 773, 10151, 18994893209] ⟨pr3, pr773, pr10151, pr18994893209, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr263729 : Nat.Prime 263729 := 
  lucas 3 [2, 2, 2, 2, 53, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr53, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177225889 : Nat.Prime 177225889 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 7, 263729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr263729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr270937 : Nat.Prime 270937 := 
  lucas 10 [2, 2, 2, 3, 3, 53, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr53, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr2529467833 : Nat.Prime 2529467833 := 
  lucas 5 [2, 2, 2, 3, 389, 270937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr389, pr270937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item448287185400344921 : Extra.Classified 448287185400344921 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [177225889, 2529467833] ⟨pr177225889, pr2529467833, trivial⟩ (by decide +kernel)⟩
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr19978877 : Nat.Prime 19978877 := 
  lucas 2 [2, 2, 17, 229, 1283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr229, pr1283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72689 : Nat.Prime 72689 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8581 : Nat.Prime 8581 := by norm_num
theorem pr51487 : Nat.Prime 51487 := 
  lucas 3 [2, 3, 8581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22455231259 : Nat.Prime 22455231259 := 
  lucas 2 [2, 3, 51487, 72689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr51487, pr72689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item448630303330118191 : Extra.Classified 448630303330118191 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [19978877, 22455231259] ⟨pr19978877, pr22455231259, trivial⟩ (by decide +kernel)⟩
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr11801 : Nat.Prime 11801 := 
  lucas 3 [2, 2, 2, 5, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23603 : Nat.Prime 23603 := 
  lucas 2 [2, 11801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47207 : Nat.Prime 47207 := 
  lucas 5 [2, 23603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1416211 : Nat.Prime 1416211 := 
  lucas 2 [2, 3, 5, 47207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr321574834120597 : Nat.Prime 321574834120597 := 
  lucas 2 [2, 2, 3, 7, 1511, 1789, 1416211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1511, pr1789, pr1416211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12862993364823881 : Nat.Prime 12862993364823881 := 
  lucas 3 [2, 2, 2, 5, 321574834120597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr321574834120597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item450204767768835839 : Extra.Classified 450204767768835839 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 12862993364823881] ⟨pr5, pr7, pr12862993364823881, trivial⟩ (by decide +kernel)⟩
theorem pr76129 : Nat.Prime 76129 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr11026373 : Nat.Prime 11026373 := 
  lucas 2 [2, 2, 7, 7, 101, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr101, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15569238677 : Nat.Prime 15569238677 := 
  lucas 2 [2, 2, 353, 11026373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr353, pr11026373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item451588087642947889 : Extra.Classified 451588087642947889 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 127, 76129, 15569238677] ⟨pr3, pr127, pr76129, pr15569238677, trivial⟩ (by decide +kernel)⟩
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr28351 : Nat.Prime 28351 := 
  lucas 6 [2, 3, 3, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28861319 : Nat.Prime 28861319 := 
  lucas 7 [2, 509, 28351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr509, pr28351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21952727348333 : Nat.Prime 21952727348333 := 
  lucas 2 [2, 2, 11, 59, 293, 28861319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr59, pr293, pr28861319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item451809081556043521 : Extra.Classified 451809081556043521 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 1871, 21952727348333] ⟨pr11, pr1871, pr21952727348333, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr231289 : Nat.Prime 231289 := 
  lucas 13 [2, 2, 2, 3, 23, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr77476229 : Nat.Prime 77476229 := 
  lucas 2 [2, 2, 97, 233, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr233, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item452733629104757981 : Extra.Classified 452733629104757981 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 31, 163, 231289, 77476229] ⟨pr5, pr31, pr163, pr231289, pr77476229, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr226882793 : Nat.Prime 226882793 := 
  lucas 3 [2, 2, 2, 43, 293, 2251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr293, pr2251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17050695659537 : Nat.Prime 17050695659537 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 61, 226882793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr61, pr226882793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item452781223239005291 : Extra.Classified 452781223239005291 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 47, 113, 17050695659537] ⟨pr5, pr47, pr113, pr17050695659537, trivial⟩ (by decide +kernel)⟩
theorem pr4649 : Nat.Prime 4649 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr51977 : Nat.Prime 51977 := 
  lucas 3 [2, 2, 2, 73, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr73, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24593 : Nat.Prime 24593 := 
  lucas 3 [2, 2, 2, 2, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1881954733 : Nat.Prime 1881954733 := 
  lucas 5 [2, 2, 3, 7, 911, 24593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr911, pr24593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item454757561019549533 : Extra.Classified 454757561019549533 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [4649, 51977, 1881954733] ⟨pr4649, pr51977, pr1881954733, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr4783 : Nat.Prime 4783 := by norm_num
theorem pr2957 : Nat.Prime 2957 := by norm_num
theorem pr780649 : Nat.Prime 780649 := 
  lucas 19 [2, 2, 2, 3, 11, 2957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr2957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4621442081 : Nat.Prime 4621442081 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 37, 780649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr37, pr780649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item455062407305359333 : Extra.Classified 455062407305359333 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 17, 173, 4783, 4621442081] ⟨pr7, pr17, pr173, pr4783, pr4621442081, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [440907675475764617, 442505185732905941, 442724694036955409, 443801649347264821, 444023602844855807, 444792259376629823, 444957671470210571, 444964715450507641, 445124257969174627, 445455274532941523, 445996011188546039, 446457791068557599, 446609299765201931, 447016349402270939, 447142996276812337, 448287185400344921, 448630303330118191, 450204767768835839, 451588087642947889, 451809081556043521, 452733629104757981, 452781223239005291, 454757561019549533, 455062407305359333]
theorem checked : Safe Extra.Classified entries :=
  cons item440907675475764617 (
  cons item442505185732905941 (
  cons item442724694036955409 (
  cons item443801649347264821 (
  cons item444023602844855807 (
  cons item444792259376629823 (
  cons item444957671470210571 (
  cons item444964715450507641 (
  cons item445124257969174627 (
  cons item445455274532941523 (
  cons item445996011188546039 (
  cons item446457791068557599 (
  cons item446609299765201931 (
  cons item447016349402270939 (
  cons item447142996276812337 (
  cons item448287185400344921 (
  cons item448630303330118191 (
  cons item450204767768835839 (
  cons item451588087642947889 (
  cons item451809081556043521 (
  cons item452733629104757981 (
  cons item452781223239005291 (
  cons item454757561019549533 (
  cons item455062407305359333 (nil))))))))))))))))))))))))
end Sieve.Check15b16
