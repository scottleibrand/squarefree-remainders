import Extra
namespace Sieve.Check15b78
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2801 : Nat.Prime 2801 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr12959 : Nat.Prime 12959 := 
  lucas 7 [2, 11, 19, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25919 : Nat.Prime 25919 := 
  lucas 11 [2, 12959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5081938331 : Nat.Prime 5081938331 := 
  lucas 2 [2, 5, 7, 2801, 25919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr2801, pr25919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1369388275569963839 : Extra.Classified 1369388275569963839 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 53, 659, 1543, 5081938331] ⟨pr5, pr53, pr659, pr1543, pr5081938331, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr2188583 : Nat.Prime 2188583 := 
  lucas 5 [2, 11, 53, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr52783 : Nat.Prime 52783 := 
  lucas 5 [2, 3, 19, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1161227 : Nat.Prime 1161227 := 
  lucas 2 [2, 11, 52783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr52783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9289817 : Nat.Prime 9289817 := 
  lucas 3 [2, 2, 2, 1161227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1161227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23625244319919383 : Nat.Prime 23625244319919383 := 
  lucas 7 [2, 7, 83, 2188583, 9289817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr83, pr2188583, pr9289817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47250488639838767 : Nat.Prime 47250488639838767 := 
  lucas 5 [2, 23625244319919383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23625244319919383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1370264170555328339 : Extra.Classified 1370264170555328339 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [29, 47250488639838767] ⟨pr29, pr47250488639838767, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr19427 : Nat.Prime 19427 := 
  lucas 2 [2, 11, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr69513523 : Nat.Prime 69513523 := 
  lucas 3 [2, 3, 13, 29, 79, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr29, pr79, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr364618587056671 : Nat.Prime 364618587056671 := 
  lucas 3 [2, 3, 3, 3, 5, 19427, 69513523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr19427, pr69513523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1370601268746026321 : Extra.Classified 1370601268746026321 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 179, 364618587056671] ⟨pr3, pr7, pr179, pr364618587056671, trivial⟩ (by decide +kernel)⟩
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr17167 : Nat.Prime 17167 := 
  lucas 3 [2, 3, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28737559 : Nat.Prime 28737559 := 
  lucas 3 [2, 3, 3, 3, 31, 17167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr17167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr269573 : Nat.Prime 269573 := 
  lucas 2 [2, 2, 19, 3547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr3547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6469753 : Nat.Prime 6469753 := 
  lucas 5 [2, 2, 2, 3, 269573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr269573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr219971603 : Nat.Prime 219971603 := 
  lucas 2 [2, 17, 6469753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr6469753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1371753981539545837 : Extra.Classified 1371753981539545837 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 31, 28737559, 219971603] ⟨pr7, pr31, pr28737559, pr219971603, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr49919 : Nat.Prime 49919 := 
  lucas 7 [2, 11, 2269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99839 : Nat.Prime 99839 := 
  lucas 11 [2, 49919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr49919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55174226249 : Nat.Prime 55174226249 := 
  lucas 3 [2, 2, 2, 37, 1867, 99839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr1867, pr99839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1372110011311302589 : Extra.Classified 1372110011311302589 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 59, 109, 1289, 55174226249] ⟨pr3, pr59, pr109, pr1289, pr55174226249, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr58217 : Nat.Prime 58217 := 
  lucas 3 [2, 2, 2, 19, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr28551806807107 : Nat.Prime 28551806807107 := 
  lucas 2 [2, 3, 11, 29, 43, 59, 101, 58217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr43, pr59, pr101, pr58217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr457399945049854141 : Nat.Prime 457399945049854141 := 
  lucas 7 [2, 2, 3, 3, 5, 89, 28551806807107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr89, pr28551806807107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1372199835149562487 : Extra.Classified 1372199835149562487 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 457399945049854141] ⟨pr3, pr457399945049854141, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr13649 : Nat.Prime 13649 := 
  lucas 3 [2, 2, 2, 2, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272981 : Nat.Prime 272981 := 
  lucas 2 [2, 2, 5, 13649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr9090674561 : Nat.Prime 9090674561 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 11, 23, 23, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr11, pr23, pr23, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1372314532082012957 : Extra.Classified 1372314532082012957 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 79, 272981, 9090674561] ⟨pr7, pr79, pr272981, pr9090674561, trivial⟩ (by decide +kernel)⟩
theorem pr1949833 : Nat.Prime 1949833 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 3, 3, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89692319 : Nat.Prime 89692319 := 
  lucas 13 [2, 23, 1949833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1949833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5821 : Nat.Prime 5821 := by norm_num
theorem pr58211 : Nat.Prime 58211 := 
  lucas 2 [2, 5, 5821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1391242901 : Nat.Prime 1391242901 := 
  lucas 2 [2, 2, 5, 5, 239, 58211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr239, pr58211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1372621822912751737 : Extra.Classified 1372621822912751737 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [11, 89692319, 1391242901] ⟨pr11, pr89692319, pr1391242901, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr10333 : Nat.Prime 10333 := 
  lucas 5 [2, 2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr152791 : Nat.Prime 152791 := 
  lucas 3 [2, 3, 5, 11, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2444657 : Nat.Prime 2444657 := 
  lucas 3 [2, 2, 2, 2, 152791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr152791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr529634939051 : Nat.Prime 529634939051 := 
  lucas 2 [2, 5, 5, 7, 619, 2444657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr619, pr2444657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1373652174128709749 : Extra.Classified 1373652174128709749 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [251, 10333, 529634939051] ⟨pr251, pr10333, pr529634939051, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr11489 : Nat.Prime 11489 := 
  lucas 3 [2, 2, 2, 2, 2, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5721523 : Nat.Prime 5721523 := 
  lucas 5 [2, 3, 83, 11489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr11489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr60913 : Nat.Prime 60913 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 3, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr14862773 : Nat.Prime 14862773 := 
  lucas 2 [2, 2, 61, 60913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr60913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240331039411 : Nat.Prime 240331039411 := 
  lucas 7 [2, 3, 5, 7, 7, 11, 14862773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr11, pr14862773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1375059569603947049 : Extra.Classified 1375059569603947049 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5721523, 240331039411] ⟨pr5721523, pr240331039411, trivial⟩ (by decide +kernel)⟩
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr458027 : Nat.Prime 458027 := 
  lucas 2 [2, 29, 53, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr53, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16488973 : Nat.Prime 16488973 := 
  lucas 2 [2, 2, 3, 3, 458027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr458027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr1658839491160081 : Nat.Prime 1658839491160081 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 173, 2423, 16488973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr173, pr2423, pr16488973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1375177938171723533 : Extra.Classified 1375177938171723533 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [829, 1658839491160081] ⟨pr829, pr1658839491160081, trivial⟩ (by decide +kernel)⟩
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr168409 : Nat.Prime 168409 := 
  lucas 7 [2, 2, 2, 3, 3, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673637 : Nat.Prime 673637 := 
  lucas 2 [2, 2, 168409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr168409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr32051 : Nat.Prime 32051 := 
  lucas 10 [2, 5, 5, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13653727 : Nat.Prime 13653727 := 
  lucas 3 [2, 3, 71, 32051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr32051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292053220531 : Nat.Prime 292053220531 := 
  lucas 7 [2, 3, 5, 23, 31, 13653727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr31, pr13653727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1377164987231888857 : Extra.Classified 1377164987231888857 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 673637, 292053220531] ⟨pr7, pr673637, pr292053220531, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr44658091 : Nat.Prime 44658091 := 
  lucas 2 [2, 3, 3, 5, 271, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr271, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr459238160613022519 : Nat.Prime 459238160613022519 := 
  lucas 7 [2, 3, 7, 13, 17, 643, 1723, 44658091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr17, pr643, pr1723, pr44658091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1377714481839067621 : Extra.Classified 1377714481839067621 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 459238160613022519] ⟨pr3, pr459238160613022519, trivial⟩ (by decide +kernel)⟩
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr853291 : Nat.Prime 853291 := 
  lucas 2 [2, 3, 3, 5, 19, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8532911 : Nat.Prime 8532911 := 
  lucas 7 [2, 5, 853291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr853291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr229739 : Nat.Prime 229739 := 
  lucas 2 [2, 17, 29, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr29, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28028159 : Nat.Prime 28028159 := 
  lucas 11 [2, 61, 229739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr229739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1377811050533547473 : Extra.Classified 1377811050533547473 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 823, 8532911, 28028159] ⟨pr7, pr823, pr8532911, pr28028159, trivial⟩ (by decide +kernel)⟩
theorem pr68443 : Nat.Prime 68443 := 
  lucas 5 [2, 3, 11, 17, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr17581 : Nat.Prime 17581 := 
  lucas 10 [2, 2, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr18997360523 : Nat.Prime 18997360523 := 
  lucas 5 [2, 7, 79, 977, 17581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr79, pr977, pr17581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr275650105410446069 : Nat.Prime 275650105410446069 := 
  lucas 2 [2, 2, 53, 68443, 18997360523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr68443, pr18997360523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1378250527052234441 : Extra.Classified 1378250527052234441 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 275650105410446069] ⟨pr5, pr275650105410446069, trivial⟩ (by decide +kernel)⟩
theorem pr5431 : Nat.Prime 5431 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr7717 : Nat.Prime 7717 := by norm_num
theorem pr277813 : Nat.Prime 277813 := 
  lucas 2 [2, 2, 3, 3, 7717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20002537 : Nat.Prime 20002537 := 
  lucas 5 [2, 2, 2, 3, 3, 277813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr277813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2917450031599 : Nat.Prime 2917450031599 := 
  lucas 3 [2, 3, 3, 3, 37, 73, 20002537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr37, pr73, pr20002537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1378486387580433727 : Extra.Classified 1378486387580433727 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 29, 5431, 2917450031599] ⟨pr3, pr29, pr5431, pr2917450031599, trivial⟩ (by decide +kernel)⟩
theorem pr859657 : Nat.Prime 859657 := 
  lucas 5 [2, 2, 2, 3, 7, 7, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr955993 : Nat.Prime 955993 := 
  lucas 5 [2, 2, 2, 3, 61, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr61, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4583030443 : Nat.Prime 4583030443 := 
  lucas 5 [2, 3, 17, 47, 955993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr47, pr955993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr275788394107663571 : Nat.Prime 275788394107663571 := 
  lucas 2 [2, 5, 7, 859657, 4583030443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr859657, pr4583030443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1378941970538334239 : Extra.Classified 1378941970538334239 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 275788394107663571] ⟨pr5, pr275788394107663571, trivial⟩ (by decide +kernel)⟩
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr1105823 : Nat.Prime 1105823 := 
  lucas 5 [2, 719, 769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr719, pr769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr1499153 : Nat.Prime 1499153 := 
  lucas 3 [2, 2, 2, 2, 43, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249878822041 : Nat.Prime 249878822041 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 463, 1499153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr463, pr1499153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1381608743129223779 : Extra.Classified 1381608743129223779 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 1105823, 249878822041] ⟨pr5, pr1105823, pr249878822041, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr37548703 : Nat.Prime 37548703 := 
  lucas 5 [2, 3, 3, 41, 83, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr83, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92369809381 : Nat.Prime 92369809381 := 
  lucas 2 [2, 2, 3, 5, 41, 37548703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr41, pr37548703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167928313454659 : Nat.Prime 167928313454659 := 
  lucas 3 [2, 3, 3, 101, 92369809381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr101, pr92369809381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1381882091418389423 : Extra.Classified 1381882091418389423 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 13, 211, 167928313454659] ⟨pr3, pr13, pr211, pr167928313454659, trivial⟩ (by decide +kernel)⟩
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr10331 : Nat.Prime 10331 := 
  lucas 2 [2, 5, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20663 : Nat.Prime 20663 := 
  lucas 5 [2, 10331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr438203 : Nat.Prime 438203 := 
  lucas 2 [2, 151, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr152654861 : Nat.Prime 152654861 := 
  lucas 2 [2, 2, 5, 79, 79, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr79, pr79, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1382226962465981641 : Extra.Classified 1382226962465981641 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [20663, 438203, 152654861] ⟨pr20663, pr438203, pr152654861, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr10091 : Nat.Prime 10091 := 
  lucas 2 [2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6899 : Nat.Prime 6899 := by norm_num
theorem pr124183 : Nat.Prime 124183 := 
  lucas 3 [2, 3, 3, 6899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1382414396859010883 : Extra.Classified 1382414396859010883 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 17, 59, 523, 701, 10091, 124183] ⟨pr3, pr17, pr59, pr523, pr701, pr10091, pr124183, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr2974409 : Nat.Prime 2974409 := 
  lucas 3 [2, 2, 2, 97, 3833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr97, pr3833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50051 : Nat.Prime 50051 := 
  lucas 2 [2, 5, 5, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr248753471 : Nat.Prime 248753471 := 
  lucas 14 [2, 5, 7, 71, 50051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr71, pr50051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1382862938104281307 : Extra.Classified 1382862938104281307 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 89, 2974409, 248753471] ⟨pr3, pr7, pr89, pr2974409, pr248753471, trivial⟩ (by decide +kernel)⟩
theorem pr21481 : Nat.Prime 21481 := 
  lucas 13 [2, 2, 2, 3, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr425783 : Nat.Prime 425783 := 
  lucas 5 [2, 7, 17, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11070359 : Nat.Prime 11070359 := 
  lucas 11 [2, 13, 425783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr425783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5468757347 : Nat.Prime 5468757347 := 
  lucas 2 [2, 13, 19, 11070359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr11070359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64411024032967 : Nat.Prime 64411024032967 := 
  lucas 3 [2, 3, 13, 151, 5468757347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr151, pr5468757347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1383613207252164191 : Extra.Classified 1383613207252164191 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [21481, 64411024032967] ⟨pr21481, pr64411024032967, trivial⟩ (by decide +kernel)⟩
theorem pr1644547 : Nat.Prime 1644547 := 
  lucas 2 [2, 3, 17, 23, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr23, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr30713 : Nat.Prime 30713 := 
  lucas 3 [2, 2, 2, 11, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr195772775514637 : Nat.Prime 195772775514637 := 
  lucas 2 [2, 2, 3, 17, 19, 30713, 1644547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr19, pr30713, pr1644547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14878730939112413 : Nat.Prime 14878730939112413 := 
  lucas 2 [2, 2, 19, 195772775514637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr195772775514637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1383721977337455433 : Extra.Classified 1383721977337455433 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 31, 14878730939112413] ⟨pr3, pr31, pr14878730939112413, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1369388275569963839, 1370264170555328339, 1370601268746026321, 1371753981539545837, 1372110011311302589, 1372199835149562487, 1372314532082012957, 1372621822912751737, 1373652174128709749, 1375059569603947049, 1375177938171723533, 1377164987231888857, 1377714481839067621, 1377811050533547473, 1378250527052234441, 1378486387580433727, 1378941970538334239, 1381608743129223779, 1381882091418389423, 1382226962465981641, 1382414396859010883, 1382862938104281307, 1383613207252164191, 1383721977337455433]
theorem checked : Safe Extra.Classified entries :=
  cons item1369388275569963839 (
  cons item1370264170555328339 (
  cons item1370601268746026321 (
  cons item1371753981539545837 (
  cons item1372110011311302589 (
  cons item1372199835149562487 (
  cons item1372314532082012957 (
  cons item1372621822912751737 (
  cons item1373652174128709749 (
  cons item1375059569603947049 (
  cons item1375177938171723533 (
  cons item1377164987231888857 (
  cons item1377714481839067621 (
  cons item1377811050533547473 (
  cons item1378250527052234441 (
  cons item1378486387580433727 (
  cons item1378941970538334239 (
  cons item1381608743129223779 (
  cons item1381882091418389423 (
  cons item1382226962465981641 (
  cons item1382414396859010883 (
  cons item1382862938104281307 (
  cons item1383613207252164191 (
  cons item1383721977337455433 (nil))))))))))))))))))))))))
end Sieve.Check15b78
