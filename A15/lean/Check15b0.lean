import Extra
namespace Sieve.Check15b0
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr16141 : Nat.Prime 16141 := 
  lucas 6 [2, 2, 3, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr562931 : Nat.Prime 562931 := 
  lucas 2 [2, 5, 41, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr50111 : Nat.Prime 50111 := 
  lucas 17 [2, 5, 5011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601333 : Nat.Prime 601333 := 
  lucas 2 [2, 2, 3, 50111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr50111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24053321 : Nat.Prime 24053321 := 
  lucas 3 [2, 2, 2, 5, 601333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr601333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item218554951467803087 : Extra.Classified 218554951467803087 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [16141, 562931, 24053321] ⟨pr16141, pr562931, pr24053321, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr5237 : Nat.Prime 5237 := by norm_num
theorem pr942661 : Nat.Prime 942661 := 
  lucas 2 [2, 2, 3, 3, 5, 5237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr31618849 : Nat.Prime 31618849 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 317, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr317, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item220175856921575207 : Extra.Classified 220175856921575207 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [83, 89, 942661, 31618849] ⟨pr83, pr89, pr942661, pr31618849, trivial⟩ (by decide +kernel)⟩
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr31337 : Nat.Prime 31337 := 
  lucas 3 [2, 2, 2, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3948463 : Nat.Prime 3948463 := 
  lucas 5 [2, 3, 3, 7, 31337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr31337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15793853 : Nat.Prime 15793853 := 
  lucas 2 [2, 2, 3948463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3948463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item221076421033039391 : Extra.Classified 221076421033039391 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 1451, 1741, 1847, 15793853] ⟨pr3, pr1451, pr1741, pr1847, pr15793853, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr12109 : Nat.Prime 12109 := 
  lucas 6 [2, 2, 3, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr295073 : Nat.Prime 295073 := 
  lucas 3 [2, 2, 2, 2, 2, 9221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr9221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr145766063 : Nat.Prime 145766063 := 
  lucas 5 [2, 13, 19, 295073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr295073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item221254700629535381 : Extra.Classified 221254700629535381 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [103, 1217, 12109, 145766063] ⟨pr103, pr1217, pr12109, pr145766063, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr22271 : Nat.Prime 22271 := 
  lucas 7 [2, 5, 17, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44543 : Nat.Prime 44543 := 
  lucas 5 [2, 22271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr20047 : Nat.Prime 20047 := 
  lucas 3 [2, 3, 13, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120283 : Nat.Prime 120283 := 
  lucas 2 [2, 3, 20047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33679241 : Nat.Prime 33679241 := 
  lucas 3 [2, 2, 2, 5, 7, 120283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr120283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item221592265504919689 : Extra.Classified 221592265504919689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 53, 929, 44543, 33679241] ⟨pr3, pr53, pr929, pr44543, pr33679241, trivial⟩ (by decide +kernel)⟩
theorem pr3847 : Nat.Prime 3847 := by norm_num
theorem pr61553 : Nat.Prime 61553 := 
  lucas 3 [2, 2, 2, 2, 3847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7489 : Nat.Prime 7489 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr883703 : Nat.Prime 883703 := 
  lucas 5 [2, 59, 7489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr7489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr4374955326146371 : Nat.Prime 4374955326146371 := 
  lucas 10 [2, 3, 5, 7, 383, 61553, 883703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr383, pr61553, pr883703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item223122721633464937 : Extra.Classified 223122721633464937 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 4374955326146371] ⟨pr3, pr17, pr4374955326146371, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr6691 : Nat.Prime 6691 := by norm_num
theorem pr749393 : Nat.Prime 749393 := 
  lucas 3 [2, 2, 2, 2, 7, 6691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr6691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2971157395537 : Nat.Prime 2971157395537 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 11, 2503, 749393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr2503, pr749393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17826944373223 : Nat.Prime 17826944373223 := 
  lucas 3 [2, 3, 2971157395537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2971157395537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item223745978828323921 : Extra.Classified 223745978828323921 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 11, 163, 17826944373223] ⟨pr7, pr11, pr163, pr17826944373223, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr176369 : Nat.Prime 176369 := 
  lucas 3 [2, 2, 2, 2, 73, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr73, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr352739 : Nat.Prime 352739 := 
  lucas 2 [2, 176369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr176369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6349303 : Nat.Prime 6349303 := 
  lucas 3 [2, 3, 3, 352739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr352739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93320719 : Nat.Prime 93320719 := 
  lucas 3 [2, 3, 17, 73, 83, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr73, pr83, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5039318827 : Nat.Prime 5039318827 := 
  lucas 2 [2, 3, 3, 3, 93320719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr93320719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item223973135023593071 : Extra.Classified 223973135023593071 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 6349303, 5039318827] ⟨pr7, pr6349303, pr5039318827, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr31513 : Nat.Prime 31513 := 
  lucas 7 [2, 2, 2, 3, 13, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr89917 : Nat.Prime 89917 := 
  lucas 2 [2, 2, 3, 59, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1989155203543 : Nat.Prime 1989155203543 := 
  lucas 3 [2, 3, 3, 3, 13, 31513, 89917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr31513, pr89917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131284243433839 : Nat.Prime 131284243433839 := 
  lucas 6 [2, 3, 11, 1989155203543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1989155203543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item224889909002166223 : Extra.Classified 224889909002166223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 571, 131284243433839] ⟨pr3, pr571, pr131284243433839, trivial⟩ (by decide +kernel)⟩
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr281777 : Nat.Prime 281777 := 
  lucas 3 [2, 2, 2, 2, 11, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr62513141 : Nat.Prime 62513141 := 
  lucas 2 [2, 2, 5, 647, 4831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr647, pr4831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item225063856641305837 : Extra.Classified 225063856641305837 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 4259, 281777, 62513141] ⟨pr3, pr4259, pr281777, pr62513141, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr3851 : Nat.Prime 3851 := by norm_num
theorem pr274268221 : Nat.Prime 274268221 := 
  lucas 18 [2, 2, 3, 5, 1187, 3851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1187, pr3851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15750126859147 : Nat.Prime 15750126859147 := 
  lucas 2 [2, 3, 17, 563, 274268221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr563, pr274268221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr724505835520763 : Nat.Prime 724505835520763 := 
  lucas 2 [2, 23, 15750126859147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr15750126859147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item225321314846957309 : Extra.Classified 225321314846957309 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [311, 724505835520763] ⟨pr311, pr724505835520763, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13441 : Nat.Prime 13441 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr24144438847 : Nat.Prime 24144438847 := 
  lucas 3 [2, 3, 11, 31, 31, 151, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31, pr31, pr151, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item225545154767056777 : Extra.Classified 225545154767056777 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 139, 13441, 24144438847] ⟨pr5, pr139, pr13441, pr24144438847, trivial⟩ (by decide +kernel)⟩
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr497113 : Nat.Prime 497113 := 
  lucas 10 [2, 2, 2, 3, 7, 11, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6343 : Nat.Prime 6343 := by norm_num
theorem pr25373 : Nat.Prime 25373 := 
  lucas 2 [2, 2, 6343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr225557519990329613 : Nat.Prime 225557519990329613 := 
  lucas 2 [2, 2, 1637, 2731, 25373, 497113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1637, pr2731, pr25373, pr497113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item225557519990329741 : Extra.Classified 225557519990329741 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [225557519990329613] ⟨pr225557519990329613, trivial⟩ (by decide +kernel)⟩
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr6047 : Nat.Prime 6047 := by norm_num
theorem pr98989391 : Nat.Prime 98989391 := 
  lucas 13 [2, 5, 1637, 6047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1637, pr6047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr791915129 : Nat.Prime 791915129 := 
  lucas 3 [2, 2, 2, 98989391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr98989391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1995626125081 : Nat.Prime 1995626125081 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 7, 791915129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr791915129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79825045003241 : Nat.Prime 79825045003241 := 
  lucas 3 [2, 2, 2, 5, 1995626125081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1995626125081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item226782952854207689 : Extra.Classified 226782952854207689 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 947, 79825045003241] ⟨pr3, pr947, pr79825045003241, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr38317 : Nat.Prime 38317 := 
  lucas 2 [2, 2, 3, 31, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433978343 : Nat.Prime 433978343 := 
  lucas 5 [2, 7, 809, 38317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr809, pr38317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr479980047359 : Nat.Prime 479980047359 := 
  lucas 13 [2, 7, 79, 433978343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr79, pr433978343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item227798050496534057 : Extra.Classified 227798050496534057 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [37, 101, 127, 479980047359] ⟨pr37, pr101, pr127, pr479980047359, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr28537 : Nat.Prime 28537 := 
  lucas 5 [2, 2, 2, 3, 29, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2337294731 : Nat.Prime 2337294731 := 
  lucas 2 [2, 5, 23, 29, 139, 2521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr29, pr139, pr2521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item228311976845048429 : Extra.Classified 228311976845048429 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 163, 28537, 2337294731] ⟨pr3, pr7, pr163, pr28537, pr2337294731, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr636017 : Nat.Prime 636017 := 
  lucas 3 [2, 2, 2, 2, 127, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr127, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr1759223023 : Nat.Prime 1759223023 := 
  lucas 5 [2, 3, 461, 636017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr461, pr636017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17592230231 : Nat.Prime 17592230231 := 
  lucas 11 [2, 5, 1759223023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1759223023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18999608649481 : Nat.Prime 18999608649481 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 5, 17592230231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr17592230231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item228546292444606957 : Extra.Classified 228546292444606957 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [23, 523, 18999608649481] ⟨pr23, pr523, pr18999608649481, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr89521 : Nat.Prime 89521 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr79699 : Nat.Prime 79699 := 
  lucas 2 [2, 3, 37, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr217897067 : Nat.Prime 217897067 := 
  lucas 2 [2, 1367, 79699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1367, pr79699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22661294969 : Nat.Prime 22661294969 := 
  lucas 3 [2, 2, 2, 13, 217897067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr217897067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item229238781921942941 : Extra.Classified 229238781921942941 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [113, 89521, 22661294969] ⟨pr113, pr89521, pr22661294969, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr50363 : Nat.Prime 50363 := 
  lucas 2 [2, 13, 13, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr31627 : Nat.Prime 31627 := 
  lucas 3 [2, 3, 3, 7, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr124104349 : Nat.Prime 124104349 := 
  lucas 6 [2, 2, 3, 3, 109, 31627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr109, pr31627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item229603570319321041 : Extra.Classified 229603570319321041 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 31, 79, 50363, 124104349] ⟨pr3, pr5, pr31, pr79, pr50363, pr124104349, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr421987 : Nat.Prime 421987 := 
  lucas 2 [2, 3, 53, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr11059 : Nat.Prime 11059 := 
  lucas 10 [2, 3, 19, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr12678391489 : Nat.Prime 12678391489 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 3, 7, 853, 11059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr853, pr11059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item230055004738552673 : Extra.Classified 230055004738552673 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [43, 421987, 12678391489] ⟨pr43, pr421987, pr12678391489, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr78059 : Nat.Prime 78059 := 
  lucas 2 [2, 31, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156119 : Nat.Prime 156119 := 
  lucas 13 [2, 78059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr78059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6277 : Nat.Prime 6277 := by norm_num
theorem pr188311 : Nat.Prime 188311 := 
  lucas 3 [2, 3, 5, 6277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr6277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31398051909613 : Nat.Prime 31398051909613 := 
  lucas 2 [2, 2, 3, 89, 156119, 188311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr156119, pr188311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item230116322445553741 : Extra.Classified 230116322445553741 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 349, 31398051909613] ⟨pr3, pr7, pr349, pr31398051909613, trivial⟩ (by decide +kernel)⟩
theorem pr100913 : Nat.Prime 100913 := 
  lucas 3 [2, 2, 2, 2, 7, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1514671633 : Nat.Prime 1514671633 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 47, 163, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr47, pr163, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr305700117001859 : Nat.Prime 305700117001859 := 
  lucas 2 [2, 100913, 1514671633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr100913, pr1514671633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item230192188102400339 : Extra.Classified 230192188102400339 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 251, 305700117001859] ⟨pr3, pr251, pr305700117001859, trivial⟩ (by decide +kernel)⟩
theorem pr4099 : Nat.Prime 4099 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr28513 : Nat.Prime 28513 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20130179 : Nat.Prime 20130179 := 
  lucas 2 [2, 353, 28513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr353, pr28513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr23083675722572077 : Nat.Prime 23083675722572077 := 
  lucas 6 [2, 2, 3, 3, 19, 409, 4099, 20130179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr409, pr4099, pr20130179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr230836757225720771 : Nat.Prime 230836757225720771 := 
  lucas 6 [2, 5, 23083675722572077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23083675722572077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item230836757225720773 : Extra.Classified 230836757225720773 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [230836757225720771] ⟨pr230836757225720771, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr17491 : Nat.Prime 17491 := 
  lucas 3 [2, 3, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr63547501 : Nat.Prime 63547501 := 
  lucas 10 [2, 2, 3, 5, 5, 5, 5, 37, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr37, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item230948299153992037 : Extra.Classified 230948299153992037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 13, 1453, 17491, 63547501] ⟨pr11, pr13, pr1453, pr17491, pr63547501, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [218554951467803087, 220175856921575207, 221076421033039391, 221254700629535381, 221592265504919689, 223122721633464937, 223745978828323921, 223973135023593071, 224889909002166223, 225063856641305837, 225321314846957309, 225545154767056777, 225557519990329741, 226782952854207689, 227798050496534057, 228311976845048429, 228546292444606957, 229238781921942941, 229603570319321041, 230055004738552673, 230116322445553741, 230192188102400339, 230836757225720773, 230948299153992037]
theorem checked : Safe Extra.Classified entries :=
  cons item218554951467803087 (
  cons item220175856921575207 (
  cons item221076421033039391 (
  cons item221254700629535381 (
  cons item221592265504919689 (
  cons item223122721633464937 (
  cons item223745978828323921 (
  cons item223973135023593071 (
  cons item224889909002166223 (
  cons item225063856641305837 (
  cons item225321314846957309 (
  cons item225545154767056777 (
  cons item225557519990329741 (
  cons item226782952854207689 (
  cons item227798050496534057 (
  cons item228311976845048429 (
  cons item228546292444606957 (
  cons item229238781921942941 (
  cons item229603570319321041 (
  cons item230055004738552673 (
  cons item230116322445553741 (
  cons item230192188102400339 (
  cons item230836757225720773 (
  cons item230948299153992037 (nil))))))))))))))))))))))))
end Sieve.Check15b0
