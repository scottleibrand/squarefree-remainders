import Extra
namespace Sieve.Check15b118
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr5227 : Nat.Prime 5227 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr5788963 : Nat.Prime 5788963 := 
  lucas 3 [2, 3, 3, 3, 23, 59, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr59, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3319 : Nat.Prime 3319 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr12837893 : Nat.Prime 12837893 := 
  lucas 2 [2, 2, 967, 3319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr967, pr3319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1942303218771554489 : Extra.Classified 1942303218771554489 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 5227, 5788963, 12837893] ⟨pr5, pr5227, pr5788963, pr12837893, trivial⟩ (by decide +kernel)⟩
theorem pr4813 : Nat.Prime 4813 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr3221497 : Nat.Prime 3221497 := 
  lucas 7 [2, 2, 2, 3, 3, 101, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr101, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2729 : Nat.Prime 2729 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr414809 : Nat.Prime 414809 := 
  lucas 3 [2, 2, 2, 19, 2729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr2729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr125272319 : Nat.Prime 125272319 := 
  lucas 7 [2, 151, 414809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr414809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1942355456437346491 : Extra.Classified 1942355456437346491 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [4813, 3221497, 125272319] ⟨pr4813, pr3221497, pr125272319, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr16927067 : Nat.Prime 16927067 := 
  lucas 2 [2, 13, 653, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr653, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236978939 : Nat.Prime 236978939 := 
  lucas 2 [2, 7, 16927067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr16927067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7229 : Nat.Prime 7229 := by norm_num
theorem pr5421751 : Nat.Prime 5421751 := 
  lucas 3 [2, 3, 5, 5, 5, 7229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr7229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23127134391039403 : Nat.Prime 23127134391039403 := 
  lucas 5 [2, 3, 3, 5421751, 236978939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5421751, pr236978939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92508537564157613 : Nat.Prime 92508537564157613 := 
  lucas 2 [2, 2, 23127134391039403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23127134391039403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1942679288847311921 : Extra.Classified 1942679288847311921 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 92508537564157613] ⟨pr3, pr7, pr92508537564157613, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr8431 : Nat.Prime 8431 := by norm_num
theorem pr185483 : Nat.Prime 185483 := 
  lucas 2 [2, 11, 8431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr8431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16693471 : Nat.Prime 16693471 := 
  lucas 3 [2, 3, 3, 5, 185483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr185483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr801286609 : Nat.Prime 801286609 := 
  lucas 11 [2, 2, 2, 2, 3, 16693471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr16693471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1942700554086475621 : Extra.Classified 1942700554086475621 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [89, 199, 367, 373, 801286609] ⟨pr89, pr199, pr367, pr373, pr801286609, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr78163 : Nat.Prime 78163 := 
  lucas 3 [2, 3, 7, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr1594057 : Nat.Prime 1594057 := 
  lucas 5 [2, 2, 2, 3, 17, 3907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr3907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3902251537 : Nat.Prime 3902251537 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 17, 1594057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr17, pr1594057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1943229457154089003 : Extra.Classified 1943229457154089003 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [23, 277, 78163, 3902251537] ⟨pr23, pr277, pr78163, pr3902251537, trivial⟩ (by decide +kernel)⟩
theorem pr4337 : Nat.Prime 4337 := by norm_num
theorem pr3967 : Nat.Prime 3967 := by norm_num
theorem pr357031 : Nat.Prime 357031 := 
  lucas 11 [2, 3, 3, 5, 3967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr3967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12853117 : Nat.Prime 12853117 := 
  lucas 2 [2, 2, 3, 3, 357031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr357031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr181609 : Nat.Prime 181609 := 
  lucas 11 [2, 2, 2, 3, 7, 23, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr23, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34868929 : Nat.Prime 34868929 := 
  lucas 19 [2, 2, 2, 2, 2, 2, 3, 181609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr181609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1943732477329042549 : Extra.Classified 1943732477329042549 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [4337, 12853117, 34868929] ⟨pr4337, pr12853117, pr34868929, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr9371 : Nat.Prime 9371 := by norm_num
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr89597 : Nat.Prime 89597 := 
  lucas 2 [2, 2, 13, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr943693 : Nat.Prime 943693 := 
  lucas 2 [2, 2, 3, 19, 4139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr4139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1945188244301306789 : Extra.Classified 1945188244301306789 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 491, 9371, 89597, 943693] ⟨pr5, pr491, pr9371, pr89597, pr943693, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr16490481877 : Nat.Prime 16490481877 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 11, 73, 241, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr11, pr73, pr241, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr305205838579517 : Nat.Prime 305205838579517 := 
  lucas 2 [2, 2, 7, 661, 16490481877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr661, pr16490481877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2441646708636137 : Nat.Prime 2441646708636137 := 
  lucas 3 [2, 2, 2, 305205838579517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr305205838579517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1945992426783017573 : Extra.Classified 1945992426783017573 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [797, 2441646708636137] ⟨pr797, pr2441646708636137, trivial⟩ (by decide +kernel)⟩
theorem pr12377 : Nat.Prime 12377 := 
  lucas 6 [2, 2, 2, 7, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr14184043 : Nat.Prime 14184043 := 
  lucas 2 [2, 3, 191, 12377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr191, pr12377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr851042581 : Nat.Prime 851042581 := 
  lucas 6 [2, 2, 3, 5, 14184043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr14184043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34849 : Nat.Prime 34849 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139397 : Nat.Prime 139397 := 
  lucas 2 [2, 2, 34849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr34849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr2286947183 : Nat.Prime 2286947183 := 
  lucas 5 [2, 13, 631, 139397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr631, pr139397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1946289433231001371 : Extra.Classified 1946289433231001371 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [851042581, 2286947183] ⟨pr851042581, pr2286947183, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr24631 : Nat.Prime 24631 := 
  lucas 3 [2, 3, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr216217 : Nat.Prime 216217 := 
  lucas 15 [2, 2, 2, 3, 3, 3, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr2833321 : Nat.Prime 2833321 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 3373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr3373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1946513285723789239 : Extra.Classified 1946513285723789239 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 43, 24631, 216217, 2833321] ⟨pr3, pr43, pr24631, pr216217, pr2833321, trivial⟩ (by decide +kernel)⟩
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr12539 : Nat.Prime 12539 := 
  lucas 2 [2, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376171 : Nat.Prime 376171 := 
  lucas 3 [2, 3, 5, 12539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr12539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13537 : Nat.Prime 13537 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr231701 : Nat.Prime 231701 := 
  lucas 3 [2, 2, 5, 5, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5175285121051 : Nat.Prime 5175285121051 := 
  lucas 2 [2, 3, 5, 5, 11, 13537, 231701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr13537, pr231701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1946792179270875737 : Extra.Classified 1946792179270875737 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [376171, 5175285121051] ⟨pr376171, pr5175285121051, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr120825751 : Nat.Prime 120825751 := 
  lucas 7 [2, 3, 5, 5, 5, 19, 61, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr19, pr61, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr7477 : Nat.Prime 7477 := by norm_num
theorem pr5375275117 : Nat.Prime 5375275117 := 
  lucas 2 [2, 2, 3, 139, 431, 7477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr139, pr431, pr7477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1948414958529413609 : Extra.Classified 1948414958529413609 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 120825751, 5375275117] ⟨pr3, pr120825751, pr5375275117, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr89959 : Nat.Prime 89959 := 
  lucas 3 [2, 3, 11, 29, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr719237 : Nat.Prime 719237 := 
  lucas 2 [2, 2, 7, 17, 1511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr1511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr85617972481 : Nat.Prime 85617972481 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 31, 719237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr31, pr719237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1948633118163840971 : Extra.Classified 1948633118163840971 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 23, 89959, 85617972481] ⟨pr11, pr23, pr89959, pr85617972481, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr8588473 : Nat.Prime 8588473 := 
  lucas 5 [2, 2, 2, 3, 449, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr449, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr529033 : Nat.Prime 529033 := 
  lucas 10 [2, 2, 2, 3, 7, 47, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr47, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr511045879 : Nat.Prime 511045879 := 
  lucas 3 [2, 3, 7, 23, 529033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr529033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75634790093 : Nat.Prime 75634790093 := 
  lucas 2 [2, 2, 37, 511045879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr511045879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1948762057723193983 : Extra.Classified 1948762057723193983 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 8588473, 75634790093] ⟨pr3, pr8588473, pr75634790093, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr12995126745611 : Nat.Prime 12995126745611 := 
  lucas 6 [2, 5, 17, 17, 109, 173, 389, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr17, pr109, pr173, pr389, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1715356730420653 : Nat.Prime 1715356730420653 := 
  lucas 2 [2, 2, 3, 11, 12995126745611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr12995126745611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1950360602488282973 : Extra.Classified 1950360602488282973 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 379, 1715356730420653] ⟨pr3, pr379, pr1715356730420653, trivial⟩ (by decide +kernel)⟩
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr5743 : Nat.Prime 5743 := by norm_num
theorem pr16421 : Nat.Prime 16421 := 
  lucas 2 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5057669 : Nat.Prime 5057669 := 
  lucas 2 [2, 2, 7, 11, 16421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr16421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2852525317 : Nat.Prime 2852525317 := 
  lucas 5 [2, 2, 3, 47, 5057669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr5057669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45640405073 : Nat.Prime 45640405073 := 
  lucas 3 [2, 2, 2, 2, 2852525317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2852525317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1951430140958410379 : Extra.Classified 1951430140958410379 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 1489, 5743, 45640405073] ⟨pr5, pr1489, pr5743, pr45640405073, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr819827 : Nat.Prime 819827 := 
  lucas 2 [2, 7, 31, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1044459599 : Nat.Prime 1044459599 := 
  lucas 7 [2, 7, 7, 13, 819827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr13, pr819827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2088919199 : Nat.Prime 2088919199 := 
  lucas 11 [2, 1044459599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1044459599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr18245401539846427 : Nat.Prime 18245401539846427 := 
  lucas 2 [2, 3, 3, 11, 31, 1423, 2088919199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr31, pr1423, pr2088919199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1952257964763569737 : Extra.Classified 1952257964763569737 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [107, 18245401539846427] ⟨pr107, pr18245401539846427, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr641639 : Nat.Prime 641639 := 
  lucas 11 [2, 31, 79, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr79, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr11197 : Nat.Prime 11197 := 
  lucas 2 [2, 2, 3, 3, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739003 : Nat.Prime 739003 := 
  lucas 2 [2, 3, 11, 11197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr196307682409639 : Nat.Prime 196307682409639 := 
  lucas 3 [2, 3, 3, 23, 641639, 739003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr641639, pr739003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1953457747658319737 : Extra.Classified 1953457747658319737 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 107, 196307682409639] ⟨pr3, pr31, pr107, pr196307682409639, trivial⟩ (by decide +kernel)⟩
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr44879 : Nat.Prime 44879 := 
  lucas 7 [2, 19, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89759 : Nat.Prime 89759 := 
  lucas 13 [2, 44879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr44879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179519 : Nat.Prime 179519 := 
  lucas 7 [2, 89759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10771141 : Nat.Prime 10771141 := 
  lucas 2 [2, 2, 3, 5, 179519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr179519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22447 : Nat.Prime 22447 := 
  lucas 3 [2, 3, 3, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32009423 : Nat.Prime 32009423 := 
  lucas 5 [2, 23, 31, 22447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr31, pr22447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1728508843 : Nat.Prime 1728508843 := 
  lucas 2 [2, 3, 3, 3, 32009423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr32009423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1954891309108493807 : Extra.Classified 1954891309108493807 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [3, 5, 7, 10771141, 1728508843] ⟨pr3, pr5, pr7, pr10771141, pr1728508843, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr263729 : Nat.Prime 263729 := 
  lucas 3 [2, 2, 2, 2, 53, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr53, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139248913 : Nat.Prime 139248913 := 
  lucas 10 [2, 2, 2, 2, 3, 11, 263729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr263729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr489320680283 : Nat.Prime 489320680283 := 
  lucas 2 [2, 7, 251, 139248913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr251, pr139248913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93098152630643581 : Nat.Prime 93098152630643581 := 
  lucas 13 [2, 2, 3, 3, 5, 7, 151, 489320680283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr151, pr489320680283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1955061205243515209 : Extra.Classified 1955061205243515209 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 93098152630643581] ⟨pr3, pr7, pr93098152630643581, trivial⟩ (by decide +kernel)⟩
theorem pr9719 : Nat.Prime 9719 := by norm_num
theorem pr311009 : Nat.Prime 311009 := 
  lucas 3 [2, 2, 2, 2, 2, 9719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr9719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr444863 : Nat.Prime 444863 := 
  lucas 5 [2, 11, 73, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr73, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr299616120227 : Nat.Prime 299616120227 := 
  lucas 2 [2, 239, 1409, 444863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr1409, pr444863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1956849508649259967 : Extra.Classified 1956849508649259967 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 311009, 299616120227] ⟨pr3, pr7, pr311009, pr299616120227, trivial⟩ (by decide +kernel)⟩
theorem pr5437 : Nat.Prime 5437 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr61507 : Nat.Prime 61507 := 
  lucas 2 [2, 3, 3, 3, 17, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2460281 : Nat.Prime 2460281 := 
  lucas 3 [2, 2, 2, 5, 61507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr61507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278789201797 : Nat.Prime 278789201797 := 
  lucas 2 [2, 2, 3, 7, 19, 71, 2460281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr19, pr71, pr2460281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1959899518990183709 : Extra.Classified 1959899518990183709 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 431, 5437, 278789201797] ⟨pr3, pr431, pr5437, pr278789201797, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr2478703 : Nat.Prime 2478703 := 
  lucas 5 [2, 3, 17, 19, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr9483101 : Nat.Prime 9483101 := 
  lucas 7 [2, 2, 5, 5, 11, 37, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr37, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1960641524593329257 : Extra.Classified 1960641524593329257 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [239, 349, 2478703, 9483101] ⟨pr239, pr349, pr2478703, pr9483101, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr560029 : Nat.Prime 560029 := 
  lucas 2 [2, 2, 3, 7, 59, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr59, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr56857 : Nat.Prime 56857 := 
  lucas 7 [2, 2, 2, 3, 23, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1364569 : Nat.Prime 1364569 := 
  lucas 7 [2, 2, 2, 3, 56857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr56857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr40123 : Nat.Prime 40123 := 
  lucas 2 [2, 3, 3, 3, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641969 : Nat.Prime 641969 := 
  lucas 3 [2, 2, 2, 2, 40123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr40123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1283939 : Nat.Prime 1283939 := 
  lucas 2 [2, 641969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr641969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2567879 : Nat.Prime 2567879 := 
  lucas 13 [2, 1283939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1283939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1962368541718857427 : Extra.Classified 1962368541718857427 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [560029, 1364569, 2567879] ⟨pr560029, pr1364569, pr2567879, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1942303218771554489, 1942355456437346491, 1942679288847311921, 1942700554086475621, 1943229457154089003, 1943732477329042549, 1945188244301306789, 1945992426783017573, 1946289433231001371, 1946513285723789239, 1946792179270875737, 1948414958529413609, 1948633118163840971, 1948762057723193983, 1950360602488282973, 1951430140958410379, 1952257964763569737, 1953457747658319737, 1954891309108493807, 1955061205243515209, 1956849508649259967, 1959899518990183709, 1960641524593329257, 1962368541718857427]
theorem checked : Safe Extra.Classified entries :=
  cons item1942303218771554489 (
  cons item1942355456437346491 (
  cons item1942679288847311921 (
  cons item1942700554086475621 (
  cons item1943229457154089003 (
  cons item1943732477329042549 (
  cons item1945188244301306789 (
  cons item1945992426783017573 (
  cons item1946289433231001371 (
  cons item1946513285723789239 (
  cons item1946792179270875737 (
  cons item1948414958529413609 (
  cons item1948633118163840971 (
  cons item1948762057723193983 (
  cons item1950360602488282973 (
  cons item1951430140958410379 (
  cons item1952257964763569737 (
  cons item1953457747658319737 (
  cons item1954891309108493807 (
  cons item1955061205243515209 (
  cons item1956849508649259967 (
  cons item1959899518990183709 (
  cons item1960641524593329257 (
  cons item1962368541718857427 (nil))))))))))))))))))))))))
end Sieve.Check15b118
