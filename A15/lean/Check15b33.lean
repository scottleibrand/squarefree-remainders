import Extra
namespace Sieve.Check15b33
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2539 : Nat.Prime 2539 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr63199 : Nat.Prime 63199 := 
  lucas 3 [2, 3, 3, 3511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65221369 : Nat.Prime 65221369 := 
  lucas 7 [2, 2, 2, 3, 43, 63199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr43, pr63199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139954682980390433 : Nat.Prime 139954682980390433 := 
  lucas 5 [2, 2, 2, 2, 2, 7, 7, 7, 7, 11, 2539, 65221369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr7, pr7, pr11, pr2539, pr65221369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item699773414901952421 : Extra.Classified 699773414901952421 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 139954682980390433] ⟨pr5, pr139954682980390433, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6361 : Nat.Prime 6361 := by norm_num
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr29756759 : Nat.Prime 29756759 := 
  lucas 7 [2, 2339, 6361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2339, pr6361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701723890739 : Nat.Prime 701723890739 := 
  lucas 2 [2, 13, 907, 29756759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr907, pr29756759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1790799369165929 : Nat.Prime 1790799369165929 := 
  lucas 3 [2, 2, 2, 11, 29, 701723890739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr29, pr701723890739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item700202553343878271 : Extra.Classified 700202553343878271 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 23, 1790799369165929] ⟨pr17, pr23, pr1790799369165929, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr76259 : Nat.Prime 76259 := 
  lucas 2 [2, 7, 13, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr38965298641 : Nat.Prime 38965298641 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 2129, 76259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr2129, pr76259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item700382111110343293 : Extra.Classified 700382111110343293 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 571, 1499, 38965298641] ⟨pr3, pr7, pr571, pr1499, pr38965298641, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr97068889 : Nat.Prime 97068889 := 
  lucas 31 [2, 2, 2, 3, 3, 3, 7, 43, 1493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr43, pr1493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr149697116824687 : Nat.Prime 149697116824687 := 
  lucas 5 [2, 3, 41, 6269, 97068889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr6269, pr97068889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item700732203856376231 : Extra.Classified 700732203856376231 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [31, 151, 149697116824687] ⟨pr31, pr151, pr149697116824687, trivial⟩ (by decide +kernel)⟩
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr137707 : Nat.Prime 137707 := 
  lucas 3 [2, 3, 59, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr10993 : Nat.Prime 10993 := 
  lucas 7 [2, 2, 2, 2, 3, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr400299103 : Nat.Prime 400299103 := 
  lucas 3 [2, 3, 3, 7, 17, 17, 10993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr17, pr10993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item700901514754280039 : Extra.Classified 700901514754280039 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 2543, 137707, 400299103] ⟨pr5, pr2543, pr137707, pr400299103, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr10501 : Nat.Prime 10501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6551 : Nat.Prime 6551 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr32377 : Nat.Prime 32377 := 
  lucas 5 [2, 2, 2, 3, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521183575043119 : Nat.Prime 521183575043119 := 
  lucas 6 [2, 3, 3, 13, 6551, 10501, 32377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr6551, pr10501, pr32377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item700991908432995071 : Extra.Classified 700991908432995071 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 269, 521183575043119] ⟨pr5, pr269, pr521183575043119, trivial⟩ (by decide +kernel)⟩
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr9859 : Nat.Prime 9859 := by norm_num
theorem pr1774621 : Nat.Prime 1774621 := 
  lucas 6 [2, 2, 3, 3, 5, 9859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr9859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9539 : Nat.Prime 9539 := by norm_num
theorem pr1220993 : Nat.Prime 1220993 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 9539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr9539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2441987 : Nat.Prime 2441987 := 
  lucas 2 [2, 1220993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1220993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item701666405409338399 : Extra.Classified 701666405409338399 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 1741, 1774621, 2441987] ⟨pr3, pr31, pr1741, pr1774621, pr2441987, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr27631 : Nat.Prime 27631 := 
  lucas 6 [2, 3, 3, 5, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr5145631 : Nat.Prime 5145631 := 
  lucas 6 [2, 3, 5, 7, 107, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr107, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item701897425925481823 : Extra.Classified 701897425925481823 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 109, 487, 27631, 5145631] ⟨pr3, pr31, pr109, pr487, pr27631, pr5145631, trivial⟩ (by decide +kernel)⟩
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1312183 : Nat.Prime 1312183 := 
  lucas 3 [2, 3, 3, 269, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr269, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28868027 : Nat.Prime 28868027 := 
  lucas 2 [2, 11, 1312183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1312183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20058715538236057 : Nat.Prime 20058715538236057 := 
  lucas 13 [2, 2, 2, 3, 11, 941, 2797, 28868027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr941, pr2797, pr28868027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item702055043838262507 : Extra.Classified 702055043838262507 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 20058715538236057] ⟨pr5, pr7, pr20058715538236057, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr61417 : Nat.Prime 61417 := 
  lucas 5 [2, 2, 2, 3, 3, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr342952529 : Nat.Prime 342952529 := 
  lucas 3 [2, 2, 2, 2, 349, 61417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr349, pr61417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr100343 : Nat.Prime 100343 := 
  lucas 5 [2, 11, 4561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11906858423636663 : Nat.Prime 11906858423636663 := 
  lucas 5 [2, 173, 100343, 342952529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr173, pr100343, pr342952529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item702504646994563373 : Extra.Classified 702504646994563373 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [59, 11906858423636663] ⟨pr59, pr11906858423636663, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17623 : Nat.Prime 17623 := 
  lucas 3 [2, 3, 3, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2857 : Nat.Prime 2857 := by norm_num
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr8489489791 : Nat.Prime 8489489791 := 
  lucas 12 [2, 3, 5, 37, 2677, 2857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr37, pr2677, pr2857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item703018699079340323 : Extra.Classified 703018699079340323 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [37, 127, 17623, 8489489791] ⟨pr37, pr127, pr17623, pr8489489791, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr3382517 : Nat.Prime 3382517 := 
  lucas 2 [2, 2, 647, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr647, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11311136849 : Nat.Prime 11311136849 := 
  lucas 3 [2, 2, 2, 2, 11, 19, 3382517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr19, pr3382517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item705091965443622499 : Extra.Classified 705091965443622499 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [37, 61, 71, 389, 11311136849] ⟨pr37, pr61, pr71, pr389, pr11311136849, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr13963 : Nat.Prime 13963 := 
  lucas 3 [2, 3, 13, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307187 : Nat.Prime 307187 := 
  lucas 2 [2, 11, 13963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr822032413 : Nat.Prime 822032413 := 
  lucas 2 [2, 2, 3, 223, 307187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr223, pr307187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr323880770723 : Nat.Prime 323880770723 := 
  lucas 2 [2, 197, 822032413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr822032413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item706592216282439937 : Extra.Classified 706592216282439937 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [59, 103, 359, 323880770723] ⟨pr59, pr103, pr359, pr323880770723, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr3741431 : Nat.Prime 3741431 := 
  lucas 7 [2, 5, 7, 11, 43, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr43, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr2146330001 : Nat.Prime 2146330001 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 5, 5, 71, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr5, pr5, pr71, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4292660003 : Nat.Prime 4292660003 := 
  lucas 2 [2, 2146330001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2146330001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr188877040133 : Nat.Prime 188877040133 := 
  lucas 2 [2, 2, 11, 4292660003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr4292660003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item706670413141850579 : Extra.Classified 706670413141850579 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3741431, 188877040133] ⟨pr3741431, pr188877040133, trivial⟩ (by decide +kernel)⟩
theorem pr9283 : Nat.Prime 9283 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr603383619043 : Nat.Prime 603383619043 := 
  lucas 2 [2, 3, 3, 3, 3, 607, 661, 9283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr607, pr661, pr9283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr20261621927463941 : Nat.Prime 20261621927463941 := 
  lucas 3 [2, 2, 5, 23, 73, 603383619043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr73, pr603383619043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item709156767461237939 : Extra.Classified 709156767461237939 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 20261621927463941] ⟨pr5, pr7, pr20261621927463941, trivial⟩ (by decide +kernel)⟩
theorem pr84701 : Nat.Prime 84701 := 
  lucas 2 [2, 2, 5, 5, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr1128209 : Nat.Prime 1128209 := 
  lucas 3 [2, 2, 2, 2, 107, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr107, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr7427737 : Nat.Prime 7427737 := 
  lucas 5 [2, 2, 2, 3, 3, 71, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item709797745427632229 : Extra.Classified 709797745427632229 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [84701, 1128209, 7427737] ⟨pr84701, pr1128209, pr7427737, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr777313631 : Nat.Prime 777313631 := 
  lucas 37 [2, 5, 149, 233, 2239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr149, pr233, pr2239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3171439614481 : Nat.Prime 3171439614481 := 
  lucas 21 [2, 2, 2, 2, 3, 5, 17, 777313631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr17, pr777313631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709914071943113927 : Nat.Prime 709914071943113927 := 
  lucas 5 [2, 7, 59, 271, 3171439614481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr271, pr3171439614481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item709914071943114439 : Extra.Classified 709914071943114439 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [709914071943113927] ⟨pr709914071943113927, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr625763 : Nat.Prime 625763 := 
  lucas 2 [2, 29, 10789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr10789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15018313 : Nat.Prime 15018313 := 
  lucas 5 [2, 2, 2, 3, 625763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr625763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr143257 : Nat.Prime 143257 := 
  lucas 5 [2, 2, 2, 3, 47, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237290862910418773 : Nat.Prime 237290862910418773 := 
  lucas 6 [2, 2, 3, 7, 13, 101, 143257, 15018313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr101, pr143257, pr15018313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item711872588731256383 : Extra.Classified 711872588731256383 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 237290862910418773] ⟨pr3, pr237290862910418773, trivial⟩ (by decide +kernel)⟩
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr8081 : Nat.Prime 8081 := by norm_num
theorem pr145459 : Nat.Prime 145459 := 
  lucas 2 [2, 3, 3, 8081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr8081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4072853 : Nat.Prime 4072853 := 
  lucas 2 [2, 2, 7, 145459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr145459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8145707 : Nat.Prime 8145707 := 
  lucas 2 [2, 4072853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4072853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15313 : Nat.Prime 15313 := 
  lucas 5 [2, 2, 2, 2, 3, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61253 : Nat.Prime 61253 := 
  lucas 2 [2, 2, 15313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367519 : Nat.Prime 367519 := 
  lucas 3 [2, 3, 61253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5987404181867 : Nat.Prime 5987404181867 := 
  lucas 2 [2, 367519, 8145707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr367519, pr8145707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20345199409984067 : Nat.Prime 20345199409984067 := 
  lucas 2 [2, 1699, 5987404181867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1699, pr5987404181867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item712081979349442409 : Extra.Classified 712081979349442409 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 20345199409984067] ⟨pr5, pr7, pr20345199409984067, trivial⟩ (by decide +kernel)⟩
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr37907 : Nat.Prime 37907 := 
  lucas 2 [2, 11, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9109 : Nat.Prime 9109 := by norm_num
theorem pr2071769179 : Nat.Prime 2071769179 := 
  lucas 2 [2, 3, 9109, 37907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9109, pr37907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30662183849201 : Nat.Prime 30662183849201 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 37, 2071769179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr37, pr2071769179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237570600463609349 : Nat.Prime 237570600463609349 := 
  lucas 2 [2, 2, 13, 149, 30662183849201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr149, pr30662183849201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item712711801390828079 : Extra.Classified 712711801390828079 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 237570600463609349] ⟨pr3, pr237570600463609349, trivial⟩ (by decide +kernel)⟩
theorem pr5279 : Nat.Prime 5279 := by norm_num
theorem pr10559 : Nat.Prime 10559 := 
  lucas 23 [2, 5279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1457143 : Nat.Prime 1457143 := 
  lucas 3 [2, 3, 23, 10559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr10559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr2650601021 : Nat.Prime 2650601021 := 
  lucas 3 [2, 2, 5, 53, 1283, 1949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr53, pr1283, pr1949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item714526373855455571 : Extra.Classified 714526373855455571 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 37, 1457143, 2650601021] ⟨pr5, pr37, pr1457143, pr2650601021, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr11071 : Nat.Prime 11071 := 
  lucas 3 [2, 3, 3, 3, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140734553 : Nat.Prime 140734553 := 
  lucas 5 [2, 2, 2, 7, 227, 11071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr227, pr11071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr489748644774139 : Nat.Prime 489748644774139 := 
  lucas 2 [2, 3, 23, 151, 167, 140734553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr151, pr167, pr140734553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1958994579096557 : Nat.Prime 1958994579096557 := 
  lucas 2 [2, 2, 489748644774139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr489748644774139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item715033021370243321 : Extra.Classified 715033021370243321 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 73, 1958994579096557] ⟨pr5, pr73, pr1958994579096557, trivial⟩ (by decide +kernel)⟩
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr91381 : Nat.Prime 91381 := 
  lucas 17 [2, 2, 3, 5, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr1691297 : Nat.Prime 1691297 := 
  lucas 3 [2, 2, 2, 2, 2, 17, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr17, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1095960457 : Nat.Prime 1095960457 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 1691297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr1691297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37262655539 : Nat.Prime 37262655539 := 
  lucas 2 [2, 17, 1095960457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1095960457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74525311079 : Nat.Prime 74525311079 := 
  lucas 7 [2, 37262655539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37262655539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item715070732429564491 : Extra.Classified 715070732429564491 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7, 91381, 74525311079] ⟨pr3, pr5, pr7, pr91381, pr74525311079, trivial⟩ (by decide +kernel)⟩
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr1999 : Nat.Prime 1999 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr52963 : Nat.Prime 52963 := 
  lucas 3 [2, 3, 7, 13, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106248650597 : Nat.Prime 106248650597 := 
  lucas 3 [2, 2, 11, 127, 359, 52963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr127, pr359, pr52963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item715545456018724739 : Extra.Classified 715545456018724739 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1123, 1999, 106248650597] ⟨pr3, pr1123, pr1999, pr106248650597, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [699773414901952421, 700202553343878271, 700382111110343293, 700732203856376231, 700901514754280039, 700991908432995071, 701666405409338399, 701897425925481823, 702055043838262507, 702504646994563373, 703018699079340323, 705091965443622499, 706592216282439937, 706670413141850579, 709156767461237939, 709797745427632229, 709914071943114439, 711872588731256383, 712081979349442409, 712711801390828079, 714526373855455571, 715033021370243321, 715070732429564491, 715545456018724739]
theorem checked : Safe Extra.Classified entries :=
  cons item699773414901952421 (
  cons item700202553343878271 (
  cons item700382111110343293 (
  cons item700732203856376231 (
  cons item700901514754280039 (
  cons item700991908432995071 (
  cons item701666405409338399 (
  cons item701897425925481823 (
  cons item702055043838262507 (
  cons item702504646994563373 (
  cons item703018699079340323 (
  cons item705091965443622499 (
  cons item706592216282439937 (
  cons item706670413141850579 (
  cons item709156767461237939 (
  cons item709797745427632229 (
  cons item709914071943114439 (
  cons item711872588731256383 (
  cons item712081979349442409 (
  cons item712711801390828079 (
  cons item714526373855455571 (
  cons item715033021370243321 (
  cons item715070732429564491 (
  cons item715545456018724739 (nil))))))))))))))))))))))))
end Sieve.Check15b33
