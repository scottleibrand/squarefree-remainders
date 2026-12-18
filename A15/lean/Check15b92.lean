import Extra
namespace Sieve.Check15b92
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr17299 : Nat.Prime 17299 := 
  lucas 2 [2, 3, 3, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr13980623 : Nat.Prime 13980623 := 
  lucas 5 [2, 67, 101, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr101, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr138911470129 : Nat.Prime 138911470129 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 23, 13980623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr23, pr13980623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1564372218666783233 : Extra.Classified 1564372218666783233 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 31, 17299, 138911470129] ⟨pr3, pr7, pr31, pr17299, pr138911470129, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr107339 : Nat.Prime 107339 := 
  lucas 6 [2, 7, 11, 17, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr17, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1502747 : Nat.Prime 1502747 := 
  lucas 2 [2, 7, 107339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr107339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7034959805801 : Nat.Prime 7034959805801 := 
  lucas 3 [2, 2, 2, 5, 5, 89, 263, 1502747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr89, pr263, pr1502747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1565046403117131071 : Extra.Classified 1565046403117131071 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 61, 521, 7034959805801] ⟨pr7, pr61, pr521, pr7034959805801, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1943107 : Nat.Prime 1943107 := 
  lucas 2 [2, 3, 11, 59, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr59, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr59443 : Nat.Prime 59443 := 
  lucas 2 [2, 3, 9907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr4787414326452649 : Nat.Prime 4787414326452649 := 
  lucas 7 [2, 2, 2, 3, 11, 157, 59443, 1943107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr157, pr59443, pr1943107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1565484484750016231 : Extra.Classified 1565484484750016231 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 109, 4787414326452649] ⟨pr3, pr109, pr4787414326452649, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr5303 : Nat.Prime 5303 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr38561 : Nat.Prime 38561 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr231367 : Nat.Prime 231367 := 
  lucas 3 [2, 3, 38561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr38561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr925469 : Nat.Prime 925469 := 
  lucas 2 [2, 2, 231367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr231367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1030630042471 : Nat.Prime 1030630042471 := 
  lucas 3 [2, 3, 5, 7, 5303, 925469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr5303, pr925469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1565596086726294559 : Extra.Classified 1565596086726294559 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 197, 701, 1030630042471] ⟨pr11, pr197, pr701, pr1030630042471, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr1351387 : Nat.Prime 1351387 := 
  lucas 2 [2, 3, 3, 193, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr193, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr986509 : Nat.Prime 986509 := 
  lucas 6 [2, 2, 3, 3, 67, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr67, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5291634277 : Nat.Prime 5291634277 := 
  lucas 2 [2, 2, 3, 3, 149, 986509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr149, pr986509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1566079023781591589 : Extra.Classified 1566079023781591589 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 73, 1351387, 5291634277] ⟨pr3, pr73, pr1351387, pr5291634277, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr13479187 : Nat.Prime 13479187 := 
  lucas 2 [2, 3, 7, 487, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr487, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33581 : Nat.Prime 33581 := 
  lucas 2 [2, 2, 5, 23, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr9469843 : Nat.Prime 9469843 := 
  lucas 3 [2, 3, 47, 33581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr33581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr492431837 : Nat.Prime 492431837 := 
  lucas 2 [2, 2, 13, 9469843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr9469843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr116213913533 : Nat.Prime 116213913533 := 
  lucas 2 [2, 2, 59, 492431837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr492431837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1566469072513137703 : Extra.Classified 1566469072513137703 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [13479187, 116213913533] ⟨pr13479187, pr116213913533, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr17737 : Nat.Prime 17737 := 
  lucas 7 [2, 2, 2, 3, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11138837 : Nat.Prime 11138837 := 
  lucas 2 [2, 2, 157, 17737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr157, pr17737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr423275807 : Nat.Prime 423275807 := 
  lucas 5 [2, 19, 11138837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr11138837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3386206457 : Nat.Prime 3386206457 := 
  lucas 3 [2, 2, 2, 423275807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr423275807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2696768049941887 : Nat.Prime 2696768049941887 := 
  lucas 5 [2, 3, 23, 29, 199, 3386206457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr29, pr199, pr3386206457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1566822237016236349 : Extra.Classified 1566822237016236349 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 83, 2696768049941887] ⟨pr7, pr83, pr2696768049941887, trivial⟩ (by decide +kernel)⟩
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr2051263 : Nat.Prime 2051263 := 
  lucas 6 [2, 3, 3, 83, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr83, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr24103 : Nat.Prime 24103 := 
  lucas 5 [2, 3, 3, 13, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15907981 : Nat.Prime 15907981 := 
  lucas 2 [2, 2, 3, 5, 11, 24103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr24103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1567190785066558177 : Extra.Classified 1567190785066558177 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 2287, 2051263, 15907981] ⟨pr3, pr7, pr2287, pr2051263, pr15907981, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr6299 : Nat.Prime 6299 := by norm_num
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr129179893 : Nat.Prime 129179893 := 
  lucas 2 [2, 2, 3, 1709, 6299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1709, pr6299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr129438252787 : Nat.Prime 129438252787 := 
  lucas 2 [2, 3, 167, 129179893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr167, pr129179893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1567213900915219321 : Extra.Classified 1567213900915219321 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 43, 47, 1997, 129438252787] ⟨pr3, pr43, pr47, pr1997, pr129438252787, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr2749 : Nat.Prime 2749 := by norm_num
theorem pr15498863 : Nat.Prime 15498863 := 
  lucas 5 [2, 2749, 2819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2749, pr2819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr219401904629 : Nat.Prime 219401904629 := 
  lucas 2 [2, 2, 3539, 15498863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3539, pr15498863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487511032085639 : Nat.Prime 487511032085639 := 
  lucas 7 [2, 11, 101, 219401904629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr101, pr219401904629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1567347968155329641 : Extra.Classified 1567347968155329641 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 643, 487511032085639] ⟨pr5, pr643, pr487511032085639, trivial⟩ (by decide +kernel)⟩
theorem pr4297 : Nat.Prime 4297 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr12953 : Nat.Prime 12953 := 
  lucas 3 [2, 2, 2, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111318083 : Nat.Prime 111318083 := 
  lucas 2 [2, 4297, 12953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4297, pr12953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4675359487 : Nat.Prime 4675359487 := 
  lucas 3 [2, 3, 7, 111318083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr111318083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41966026755313 : Nat.Prime 41966026755313 := 
  lucas 5 [2, 2, 2, 2, 3, 11, 17, 4675359487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr17, pr4675359487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1567640929444717117 : Extra.Classified 1567640929444717117 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 31, 241, 41966026755313] ⟨pr5, pr31, pr241, pr41966026755313, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr2011033 : Nat.Prime 2011033 := 
  lucas 5 [2, 2, 2, 3, 3, 17, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr17, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29443 : Nat.Prime 29443 := 
  lucas 2 [2, 3, 7, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7242979 : Nat.Prime 7242979 := 
  lucas 2 [2, 3, 41, 29443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr29443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr156086197451 : Nat.Prime 156086197451 := 
  lucas 2 [2, 5, 5, 431, 7242979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr431, pr7242979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1569472469592385439 : Extra.Classified 1569472469592385439 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 2011033, 156086197451] ⟨pr5, pr2011033, pr156086197451, trivial⟩ (by decide +kernel)⟩
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr84697 : Nat.Prime 84697 := 
  lucas 11 [2, 2, 2, 3, 3529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1355153 : Nat.Prime 1355153 := 
  lucas 3 [2, 2, 2, 2, 84697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr84697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr288803 : Nat.Prime 288803 := 
  lucas 2 [2, 197, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3913722518591 : Nat.Prime 3913722518591 := 
  lucas 7 [2, 5, 288803, 1355153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr288803, pr1355153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr40111 : Nat.Prime 40111 := 
  lucas 3 [2, 3, 5, 7, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313966647886407203 : Nat.Prime 313966647886407203 := 
  lucas 2 [2, 40111, 3913722518591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40111, pr3913722518591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1569833239432036079 : Extra.Classified 1569833239432036079 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 313966647886407203] ⟨pr5, pr313966647886407203, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr150791 : Nat.Prime 150791 := 
  lucas 7 [2, 5, 17, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr231299217836509 : Nat.Prime 231299217836509 := 
  lucas 2 [2, 2, 3, 17, 101, 109, 683, 150791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr101, pr109, pr683, pr150791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2312992178365091 : Nat.Prime 2312992178365091 := 
  lucas 6 [2, 5, 231299217836509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr231299217836509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1570521689109896791 : Extra.Classified 1570521689109896791 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 97, 2312992178365091] ⟨pr7, pr97, pr2312992178365091, trivial⟩ (by decide +kernel)⟩
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr3877 : Nat.Prime 3877 := by norm_num
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr47317 : Nat.Prime 47317 := 
  lucas 6 [2, 2, 3, 3943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr104731964173165387 : Nat.Prime 104731964173165387 := 
  lucas 2 [2, 3, 47, 1213, 1669, 3877, 47317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr1213, pr1669, pr3877, pr47317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1570979462597480821 : Extra.Classified 1570979462597480821 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 104731964173165387] ⟨pr3, pr5, pr104731964173165387, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2591 : Nat.Prime 2591 := by norm_num
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr796769 : Nat.Prime 796769 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 3557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr3557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4211 : Nat.Prime 4211 := by norm_num
theorem pr1423319 : Nat.Prime 1423319 := 
  lucas 14 [2, 13, 13, 4211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr4211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1572012048891471727 : Extra.Classified 1572012048891471727 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 107, 2591, 796769, 1423319] ⟨pr5, pr107, pr2591, pr796769, pr1423319, trivial⟩ (by decide +kernel)⟩
theorem pr8369 : Nat.Prime 8369 := by norm_num
theorem pr120121 : Nat.Prime 120121 := 
  lucas 29 [2, 2, 2, 3, 5, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11531617 : Nat.Prime 11531617 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 120121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr120121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2509210669499 : Nat.Prime 2509210669499 := 
  lucas 2 [2, 13, 8369, 11531617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr8369, pr11531617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr135497376152947 : Nat.Prime 135497376152947 := 
  lucas 2 [2, 3, 3, 3, 2509210669499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2509210669499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1573260034511867681 : Extra.Classified 1573260034511867681 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 683, 135497376152947] ⟨pr17, pr683, pr135497376152947, trivial⟩ (by decide +kernel)⟩
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr19157 : Nat.Prime 19157 := 
  lucas 2 [2, 2, 4789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2809241 : Nat.Prime 2809241 := 
  lucas 3 [2, 2, 2, 5, 7, 79, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr79, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr2346772509617 : Nat.Prime 2346772509617 := 
  lucas 3 [2, 2, 2, 2, 109, 479, 2809241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr109, pr479, pr2809241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1573499233835650417 : Extra.Classified 1573499233835650417 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 19157, 2346772509617] ⟨pr5, pr7, pr19157, pr2346772509617, trivial⟩ (by decide +kernel)⟩
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr15667 : Nat.Prime 15667 := 
  lucas 2 [2, 3, 7, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10778897 : Nat.Prime 10778897 := 
  lucas 3 [2, 2, 2, 2, 43, 15667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr15667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr9343 : Nat.Prime 9343 := by norm_num
theorem pr81601763 : Nat.Prime 81601763 := 
  lucas 2 [2, 11, 397, 9343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr397, pr9343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1573563250129390283 : Extra.Classified 1573563250129390283 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1789, 10778897, 81601763] ⟨pr1789, pr10778897, pr81601763, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr474433 : Nat.Prime 474433 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 7, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr114743 : Nat.Prime 114743 := 
  lucas 5 [2, 103, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229487 : Nat.Prime 229487 := 
  lucas 5 [2, 114743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr114743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1376923 : Nat.Prime 1376923 := 
  lucas 2 [2, 3, 229487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr229487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23493760270176277 : Nat.Prime 23493760270176277 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 37, 474433, 1376923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr37, pr474433, pr1376923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1574081938101811583 : Extra.Classified 1574081938101811583 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [67, 23493760270176277] ⟨pr67, pr23493760270176277, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1627099 : Nat.Prime 1627099 := 
  lucas 10 [2, 3, 11, 89, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr89, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr138219930083 : Nat.Prime 138219930083 := 
  lucas 5 [2, 13, 31, 37, 967, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr37, pr967, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1574282570126836567 : Extra.Classified 1574282570126836567 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 1627099, 138219930083] ⟨pr7, pr1627099, pr138219930083, trivial⟩ (by decide +kernel)⟩
theorem pr2273 : Nat.Prime 2273 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr62461591 : Nat.Prime 62461591 := 
  lucas 3 [2, 3, 5, 31, 47, 1429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr47, pr1429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71839449349559 : Nat.Prime 71839449349559 := 
  lucas 11 [2, 11, 23, 2273, 62461591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr2273, pr62461591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1574505211394284859 : Extra.Classified 1574505211394284859 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 31, 101, 71839449349559] ⟨pr7, pr31, pr101, pr71839449349559, trivial⟩ (by decide +kernel)⟩
theorem pr6379 : Nat.Prime 6379 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr18047 : Nat.Prime 18047 := 
  lucas 5 [2, 7, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13853298489169 : Nat.Prime 13853298489169 := 
  lucas 11 [2, 2, 2, 2, 3, 23, 109, 6379, 18047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr109, pr6379, pr18047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr10029788106158357 : Nat.Prime 10029788106158357 := 
  lucas 2 [2, 2, 181, 13853298489169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr181, pr13853298489169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1574676732666862057 : Extra.Classified 1574676732666862057 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [157, 10029788106158357] ⟨pr157, pr10029788106158357, trivial⟩ (by decide +kernel)⟩
theorem pr188957 : Nat.Prime 188957 := 
  lucas 2 [2, 2, 97, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr5009 : Nat.Prime 5009 := by norm_num
theorem pr105229 : Nat.Prime 105229 := 
  lucas 2 [2, 2, 3, 3, 37, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1054184123 : Nat.Prime 1054184123 := 
  lucas 2 [2, 5009, 105229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5009, pr105229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1191228058991 : Nat.Prime 1191228058991 := 
  lucas 11 [2, 5, 113, 1054184123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr113, pr1054184123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1575636162399336773 : Extra.Classified 1575636162399336773 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 188957, 1191228058991] ⟨pr7, pr188957, pr1191228058991, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1564372218666783233, 1565046403117131071, 1565484484750016231, 1565596086726294559, 1566079023781591589, 1566469072513137703, 1566822237016236349, 1567190785066558177, 1567213900915219321, 1567347968155329641, 1567640929444717117, 1569472469592385439, 1569833239432036079, 1570521689109896791, 1570979462597480821, 1572012048891471727, 1573260034511867681, 1573499233835650417, 1573563250129390283, 1574081938101811583, 1574282570126836567, 1574505211394284859, 1574676732666862057, 1575636162399336773]
theorem checked : Safe Extra.Classified entries :=
  cons item1564372218666783233 (
  cons item1565046403117131071 (
  cons item1565484484750016231 (
  cons item1565596086726294559 (
  cons item1566079023781591589 (
  cons item1566469072513137703 (
  cons item1566822237016236349 (
  cons item1567190785066558177 (
  cons item1567213900915219321 (
  cons item1567347968155329641 (
  cons item1567640929444717117 (
  cons item1569472469592385439 (
  cons item1569833239432036079 (
  cons item1570521689109896791 (
  cons item1570979462597480821 (
  cons item1572012048891471727 (
  cons item1573260034511867681 (
  cons item1573499233835650417 (
  cons item1573563250129390283 (
  cons item1574081938101811583 (
  cons item1574282570126836567 (
  cons item1574505211394284859 (
  cons item1574676732666862057 (
  cons item1575636162399336773 (nil))))))))))))))))))))))))
end Sieve.Check15b92
