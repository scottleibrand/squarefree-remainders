import Extra
namespace Sieve.Check15b81
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr24371 : Nat.Prime 24371 := 
  lucas 2 [2, 5, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr3042097500538841 : Nat.Prime 3042097500538841 := 
  lucas 3 [2, 2, 2, 5, 23, 79, 643, 2671, 24371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr79, pr643, pr2671, pr24371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr200778435035563507 : Nat.Prime 200778435035563507 := 
  lucas 2 [2, 3, 11, 3042097500538841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr3042097500538841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1405449045248945573 : Extra.Classified 1405449045248945573 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 200778435035563507] ⟨pr7, pr200778435035563507, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr9321089 : Nat.Prime 9321089 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 101, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr101, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr74848344671 : Nat.Prime 74848344671 := 
  lucas 14 [2, 5, 11, 73, 9321089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr73, pr9321089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1407238323586682357 : Extra.Classified 1407238323586682357 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 137, 1307, 74848344671] ⟨pr3, pr5, pr7, pr137, pr1307, pr74848344671, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr72923 : Nat.Prime 72923 := 
  lucas 2 [2, 19, 19, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr14723 : Nat.Prime 14723 := 
  lucas 2 [2, 17, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr471137 : Nat.Prime 471137 := 
  lucas 3 [2, 2, 2, 2, 2, 14723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr14723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3697 : Nat.Prime 3697 := by norm_num
theorem pr244003 : Nat.Prime 244003 := 
  lucas 3 [2, 3, 11, 3697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr3697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr976013 : Nat.Prime 976013 := 
  lucas 2 [2, 2, 244003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr244003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5856079 : Nat.Prime 5856079 := 
  lucas 3 [2, 3, 976013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr976013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1408369806971460407 : Extra.Classified 1408369806971460407 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 72923, 471137, 5856079] ⟨pr7, pr72923, pr471137, pr5856079, trivial⟩ (by decide +kernel)⟩
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr178021 : Nat.Prime 178021 := 
  lucas 2 [2, 2, 3, 3, 5, 23, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr23, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr16127 : Nat.Prime 16127 := 
  lucas 5 [2, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22967557337 : Nat.Prime 22967557337 := 
  lucas 3 [2, 2, 2, 16127, 178021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr16127, pr178021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1408612027900009223 : Extra.Classified 1408612027900009223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 1181, 4721, 22967557337] ⟨pr11, pr1181, pr4721, pr22967557337, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr18859 : Nat.Prime 18859 := 
  lucas 2 [2, 3, 7, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr86341 : Nat.Prime 86341 := 
  lucas 2 [2, 2, 3, 5, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1036093 : Nat.Prime 1036093 := 
  lucas 6 [2, 2, 3, 86341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr86341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr20959 : Nat.Prime 20959 := 
  lucas 7 [2, 3, 7, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6552513741338129 : Nat.Prime 6552513741338129 := 
  lucas 3 [2, 2, 2, 2, 18859, 20959, 1036093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr18859, pr20959, pr1036093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1408790454387697991 : Extra.Classified 1408790454387697991 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 43, 6552513741338129] ⟨pr5, pr43, pr6552513741338129, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr7853 : Nat.Prime 7853 := by norm_num
theorem pr10523021 : Nat.Prime 10523021 := 
  lucas 2 [2, 2, 5, 67, 7853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr67, pr7853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3472596931 : Nat.Prime 3472596931 := 
  lucas 12 [2, 3, 5, 11, 10523021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr10523021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr1068469 : Nat.Prime 1068469 := 
  lucas 2 [2, 2, 3, 269, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr269, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14841448681074557 : Nat.Prime 14841448681074557 := 
  lucas 2 [2, 2, 1068469, 3472596931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1068469, pr3472596931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1409937624702083171 : Extra.Classified 1409937624702083171 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 19, 14841448681074557] ⟨pr5, pr19, pr14841448681074557, trivial⟩ (by decide +kernel)⟩
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr22369 : Nat.Prime 22369 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60859 : Nat.Prime 60859 := 
  lucas 3 [2, 3, 3, 3, 7, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7039 : Nat.Prime 7039 := by norm_num
theorem pr492731 : Nat.Prime 492731 := 
  lucas 2 [2, 5, 7, 7039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr985463 : Nat.Prime 985463 := 
  lucas 5 [2, 492731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr492731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1409984766429690271 : Extra.Classified 1409984766429690271 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1051, 22369, 60859, 985463] ⟨pr1051, pr22369, pr60859, pr985463, trivial⟩ (by decide +kernel)⟩
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr3359 : Nat.Prime 3359 := by norm_num
theorem pr4380137 : Nat.Prime 4380137 := 
  lucas 3 [2, 2, 2, 163, 3359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr163, pr3359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr8539 : Nat.Prime 8539 := by norm_num
theorem pr186952867 : Nat.Prime 186952867 := 
  lucas 2 [2, 3, 41, 89, 8539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr89, pr8539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1410928809914788249 : Extra.Classified 1410928809914788249 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1723, 4380137, 186952867] ⟨pr1723, pr4380137, pr186952867, trivial⟩ (by decide +kernel)⟩
theorem pr9803 : Nat.Prime 9803 := by norm_num
theorem pr352909 : Nat.Prime 352909 := 
  lucas 2 [2, 2, 3, 3, 9803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr9803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr623593381 : Nat.Prime 623593381 := 
  lucas 2 [2, 2, 3, 5, 29, 443, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr29, pr443, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571211536997 : Nat.Prime 571211536997 := 
  lucas 2 [2, 2, 229, 623593381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr229, pr623593381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1411099846170520423 : Extra.Classified 1411099846170520423 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 352909, 571211536997] ⟨pr7, pr352909, pr571211536997, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr18797 : Nat.Prime 18797 := 
  lucas 3 [2, 2, 37, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr12687533 : Nat.Prime 12687533 := 
  lucas 2 [2, 2, 11, 13, 41, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr41, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21463880202091 : Nat.Prime 21463880202091 := 
  lucas 2 [2, 3, 3, 5, 18797, 12687533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr18797, pr12687533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1411271587167685357 : Extra.Classified 1411271587167685357 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 31, 101, 21463880202091] ⟨pr3, pr7, pr31, pr101, pr21463880202091, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr60761 : Nat.Prime 60761 := 
  lucas 6 [2, 2, 2, 5, 7, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr121523 : Nat.Prime 121523 := 
  lucas 2 [2, 60761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr60761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr14529971 : Nat.Prime 14529971 := 
  lucas 2 [2, 5, 7, 7, 13, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr13, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523078957 : Nat.Prime 523078957 := 
  lucas 2 [2, 2, 3, 3, 14529971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr14529971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127132248183023 : Nat.Prime 127132248183023 := 
  lucas 5 [2, 121523, 523078957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr121523, pr523078957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23138069169310187 : Nat.Prime 23138069169310187 := 
  lucas 6 [2, 7, 13, 127132248183023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr127132248183023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1411422219327921439 : Extra.Classified 1411422219327921439 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [61, 23138069169310187] ⟨pr61, pr23138069169310187, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr882169 : Nat.Prime 882169 := 
  lucas 11 [2, 2, 2, 3, 7, 59, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr59, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr15259 : Nat.Prime 15259 := 
  lucas 2 [2, 3, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10328389849 : Nat.Prime 10328389849 := 
  lucas 13 [2, 2, 2, 3, 3, 7, 17, 79, 15259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr17, pr79, pr15259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1412264728428917323 : Extra.Classified 1412264728428917323 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [5, 31, 882169, 10328389849] ⟨pr5, pr31, pr882169, pr10328389849, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr36341 : Nat.Prime 36341 := 
  lucas 2 [2, 2, 5, 23, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr283121 : Nat.Prime 283121 := 
  lucas 3 [2, 2, 2, 2, 5, 3539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr3539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8493631 : Nat.Prime 8493631 := 
  lucas 3 [2, 3, 5, 283121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr283121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101923573 : Nat.Prime 101923573 := 
  lucas 2 [2, 2, 3, 8493631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8493631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr59727213779 : Nat.Prime 59727213779 := 
  lucas 2 [2, 293, 101923573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr293, pr101923573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1413025886038658053 : Extra.Classified 1413025886038658053 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 36341, 59727213779] ⟨pr3, pr7, pr31, pr36341, pr59727213779, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr3815533 : Nat.Prime 3815533 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 7, 7, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr7, pr7, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr297085030447 : Nat.Prime 297085030447 := 
  lucas 5 [2, 3, 19, 683, 3815533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr683, pr3815533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1414491050770261153 : Extra.Classified 1414491050770261153 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [61, 89, 877, 297085030447] ⟨pr61, pr89, pr877, pr297085030447, trivial⟩ (by decide +kernel)⟩
theorem pr3779 : Nat.Prime 3779 := by norm_num
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr31307 : Nat.Prime 31307 := 
  lucas 2 [2, 11, 1423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr187843 : Nat.Prime 187843 := 
  lucas 2 [2, 3, 31307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20369 : Nat.Prime 20369 := 
  lucas 3 [2, 2, 2, 2, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244429 : Nat.Prime 244429 := 
  lucas 6 [2, 2, 3, 20369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr20369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2444291 : Nat.Prime 2444291 := 
  lucas 6 [2, 5, 244429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr244429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19554329 : Nat.Prime 19554329 := 
  lucas 3 [2, 2, 2, 2444291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2444291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39108659 : Nat.Prime 39108659 := 
  lucas 2 [2, 19554329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19554329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1415842707677025521 : Extra.Classified 1415842707677025521 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 3779, 187843, 39108659] ⟨pr3, pr17, pr3779, pr187843, pr39108659, trivial⟩ (by decide +kernel)⟩
theorem pr19531 : Nat.Prime 19531 := 
  lucas 13 [2, 3, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr455267611 : Nat.Prime 455267611 := 
  lucas 7 [2, 3, 3, 5, 7, 37, 19531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr37, pr19531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr11923 : Nat.Prime 11923 := 
  lucas 5 [2, 3, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr868504916152481 : Nat.Prime 868504916152481 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 11923, 455267611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr11923, pr455267611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1416531518244700607 : Extra.Classified 1416531518244700607 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 233, 868504916152481] ⟨pr7, pr233, pr868504916152481, trivial⟩ (by decide +kernel)⟩
theorem pr25537 : Nat.Prime 25537 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr102149 : Nat.Prime 102149 := 
  lucas 2 [2, 2, 25537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr25537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127481953 : Nat.Prime 127481953 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 13, 102149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr102149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509927813 : Nat.Prime 509927813 := 
  lucas 2 [2, 2, 127481953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr127481953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr3679741084170601 : Nat.Prime 3679741084170601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 19, 211, 509927813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr19, pr211, pr509927813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1416700317405681389 : Extra.Classified 1416700317405681389 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 11, 3679741084170601] ⟨pr5, pr7, pr11, pr3679741084170601, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr17681 : Nat.Prime 17681 := 
  lucas 3 [2, 2, 2, 2, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106087 : Nat.Prime 106087 := 
  lucas 3 [2, 3, 17681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr6935143 : Nat.Prime 6935143 := 
  lucas 5 [2, 3, 347, 3331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr347, pr3331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1417103615346766267 : Extra.Classified 1417103615346766267 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 31, 139, 149, 106087, 6935143] ⟨pr3, pr31, pr139, pr149, pr106087, pr6935143, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr8311 : Nat.Prime 8311 := by norm_num
theorem pr21990907 : Nat.Prime 21990907 := 
  lucas 2 [2, 3, 3, 3, 7, 7, 8311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr7, pr8311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr59443 : Nat.Prime 59443 := 
  lucas 2 [2, 3, 9907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31742563 : Nat.Prime 31742563 := 
  lucas 5 [2, 3, 89, 59443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr59443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1417734982026395887 : Extra.Classified 1417734982026395887 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 677, 21990907, 31742563] ⟨pr3, pr677, pr21990907, pr31742563, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr101573 : Nat.Prime 101573 := 
  lucas 2 [2, 2, 67, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr26267 : Nat.Prime 26267 := 
  lucas 2 [2, 23, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr17903166929 : Nat.Prime 17903166929 := 
  lucas 3 [2, 2, 2, 2, 41, 1039, 26267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr41, pr1039, pr26267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283682626418773453 : Nat.Prime 283682626418773453 := 
  lucas 2 [2, 2, 3, 13, 101573, 17903166929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr101573, pr17903166929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1418413132093867267 : Extra.Classified 1418413132093867267 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 283682626418773453] ⟨pr5, pr283682626418773453, trivial⟩ (by decide +kernel)⟩
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr1083583 : Nat.Prime 1083583 := 
  lucas 3 [2, 3, 3, 37, 1627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr1627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32507491 : Nat.Prime 32507491 := 
  lucas 2 [2, 3, 5, 1083583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1083583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr32755263096403 : Nat.Prime 32755263096403 := 
  lucas 2 [2, 3, 3, 7, 11, 727, 32507491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr727, pr32507491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1419580347335009633 : Extra.Classified 1419580347335009633 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [19, 2281, 32755263096403] ⟨pr19, pr2281, pr32755263096403, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr3413 : Nat.Prime 3413 := by norm_num
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr15761896123 : Nat.Prime 15761896123 := 
  lucas 2 [2, 3, 7, 31, 3413, 3547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr3413, pr3547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr556426456934147 : Nat.Prime 556426456934147 := 
  lucas 5 [2, 19, 929, 15761896123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr929, pr15761896123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1420556744552877299 : Extra.Classified 1420556744552877299 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 23, 37, 556426456934147] ⟨pr3, pr23, pr37, pr556426456934147, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr95327 : Nat.Prime 95327 := 
  lucas 5 [2, 7, 11, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4194389 : Nat.Prime 4194389 := 
  lucas 2 [2, 2, 11, 95327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr95327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28614121759 : Nat.Prime 28614121759 := 
  lucas 13 [2, 3, 3, 379, 4194389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr379, pr4194389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1420941089687923057 : Extra.Classified 1420941089687923057 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 409, 3469, 28614121759] ⟨pr5, pr7, pr409, pr3469, pr28614121759, trivial⟩ (by decide +kernel)⟩
theorem pr4651 : Nat.Prime 4651 := by norm_num
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr177763 : Nat.Prime 177763 := 
  lucas 2 [2, 3, 13, 43, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr43, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3413760653 : Nat.Prime 3413760653 := 
  lucas 2 [2, 2, 4801, 177763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4801, pr177763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr203008446591758959 : Nat.Prime 203008446591758959 := 
  lucas 3 [2, 3, 2131, 4651, 3413760653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2131, pr4651, pr3413760653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1421059126142316809 : Extra.Classified 1421059126142316809 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 203008446591758959] ⟨pr7, pr203008446591758959, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1405449045248945573, 1407238323586682357, 1408369806971460407, 1408612027900009223, 1408790454387697991, 1409937624702083171, 1409984766429690271, 1410928809914788249, 1411099846170520423, 1411271587167685357, 1411422219327921439, 1412264728428917323, 1413025886038658053, 1414491050770261153, 1415842707677025521, 1416531518244700607, 1416700317405681389, 1417103615346766267, 1417734982026395887, 1418413132093867267, 1419580347335009633, 1420556744552877299, 1420941089687923057, 1421059126142316809]
theorem checked : Safe Extra.Classified entries :=
  cons item1405449045248945573 (
  cons item1407238323586682357 (
  cons item1408369806971460407 (
  cons item1408612027900009223 (
  cons item1408790454387697991 (
  cons item1409937624702083171 (
  cons item1409984766429690271 (
  cons item1410928809914788249 (
  cons item1411099846170520423 (
  cons item1411271587167685357 (
  cons item1411422219327921439 (
  cons item1412264728428917323 (
  cons item1413025886038658053 (
  cons item1414491050770261153 (
  cons item1415842707677025521 (
  cons item1416531518244700607 (
  cons item1416700317405681389 (
  cons item1417103615346766267 (
  cons item1417734982026395887 (
  cons item1418413132093867267 (
  cons item1419580347335009633 (
  cons item1420556744552877299 (
  cons item1420941089687923057 (
  cons item1421059126142316809 (nil))))))))))))))))))))))))
end Sieve.Check15b81
