import Extra
namespace Sieve.Check15b97
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr883471 : Nat.Prime 883471 := 
  lucas 3 [2, 3, 5, 7, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr1328969 : Nat.Prime 1328969 := 
  lucas 3 [2, 2, 2, 283, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr283, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr2410749767 : Nat.Prime 2410749767 := 
  lucas 5 [2, 907, 1328969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr907, pr1328969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1637837353191566641 : Extra.Classified 1637837353191566641 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [769, 883471, 2410749767] ⟨pr769, pr883471, pr2410749767, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr21149 : Nat.Prime 21149 := 
  lucas 3 [2, 2, 17, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr634471 : Nat.Prime 634471 := 
  lucas 3 [2, 3, 5, 21149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr21149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr9721511 : Nat.Prime 9721511 := 
  lucas 7 [2, 5, 41, 131, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr131, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11276952761 : Nat.Prime 11276952761 := 
  lucas 3 [2, 2, 2, 5, 29, 9721511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr29, pr9721511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1638471984406394827 : Extra.Classified 1638471984406394827 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [229, 634471, 11276952761] ⟨pr229, pr634471, pr11276952761, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr8081 : Nat.Prime 8081 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr123817 : Nat.Prime 123817 := 
  lucas 13 [2, 2, 2, 3, 7, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr495269 : Nat.Prime 495269 := 
  lucas 2 [2, 2, 123817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr123817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3559 : Nat.Prime 3559 := by norm_num
theorem pr64063 : Nat.Prime 64063 := 
  lucas 3 [2, 3, 3, 3559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253827343577 : Nat.Prime 253827343577 := 
  lucas 3 [2, 2, 2, 64063, 495269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr64063, pr495269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1638891831993143879 : Extra.Classified 1638891831993143879 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 47, 8081, 253827343577] ⟨pr17, pr47, pr8081, pr253827343577, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr14787959 : Nat.Prime 14787959 := 
  lucas 7 [2, 43, 373, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr373, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5381 : Nat.Prime 5381 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr20533897 : Nat.Prime 20533897 := 
  lucas 5 [2, 2, 2, 3, 3, 53, 5381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr53, pr5381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1232033821 : Nat.Prime 1232033821 := 
  lucas 2 [2, 2, 3, 5, 20533897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr20533897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7392202927 : Nat.Prime 7392202927 := 
  lucas 7 [2, 3, 1232033821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1232033821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1639733907062343991 : Extra.Classified 1639733907062343991 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 14787959, 7392202927] ⟨pr3, pr5, pr14787959, pr7392202927, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr15918541 : Nat.Prime 15918541 := 
  lucas 2 [2, 2, 3, 5, 11, 89, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr89, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8677 : Nat.Prime 8677 := by norm_num
theorem pr520621 : Nat.Prime 520621 := 
  lucas 2 [2, 2, 3, 5, 8677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr8677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46855891 : Nat.Prime 46855891 := 
  lucas 10 [2, 3, 3, 5, 520621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr520621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1640184450923093681 : Extra.Classified 1640184450923093681 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 733, 15918541, 46855891] ⟨pr3, pr733, pr15918541, pr46855891, trivial⟩ (by decide +kernel)⟩
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr89101 : Nat.Prime 89101 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr4073 : Nat.Prime 4073 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr7021853 : Nat.Prime 7021853 := 
  lucas 2 [2, 2, 431, 4073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr431, pr4073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15967693723 : Nat.Prime 15967693723 := 
  lucas 2 [2, 3, 379, 7021853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr379, pr7021853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1640416312610215583 : Extra.Classified 1640416312610215583 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1153, 89101, 15967693723] ⟨pr1153, pr89101, pr15967693723, trivial⟩ (by decide +kernel)⟩
theorem pr1873 : Nat.Prime 1873 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr348553 : Nat.Prime 348553 := 
  lucas 5 [2, 2, 2, 3, 3, 47, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr47, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2091319 : Nat.Prime 2091319 := 
  lucas 3 [2, 3, 348553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr348553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr130981 : Nat.Prime 130981 := 
  lucas 6 [2, 2, 3, 5, 37, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139625747 : Nat.Prime 139625747 := 
  lucas 2 [2, 13, 41, 130981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr41, pr130981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1640759112079856399 : Extra.Classified 1640759112079856399 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1873, 2091319, 139625747] ⟨pr3, pr1873, pr2091319, pr139625747, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr2021029 : Nat.Prime 2021029 := 
  lucas 6 [2, 2, 3, 17, 9907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr9907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr352481 : Nat.Prime 352481 := 
  lucas 7 [2, 2, 2, 2, 2, 5, 2203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr2203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139582477 : Nat.Prime 139582477 := 
  lucas 2 [2, 2, 3, 3, 11, 352481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr352481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1640977060647682073 : Extra.Classified 1640977060647682073 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 277, 2021029, 139582477] ⟨pr3, pr7, pr277, pr2021029, pr139582477, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr5610977 : Nat.Prime 5610977 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 37, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr37, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr36691 : Nat.Prime 36691 := 
  lucas 2 [2, 3, 5, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41818934161 : Nat.Prime 41818934161 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 5, 1583, 36691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr1583, pr36691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1642515544193197207 : Extra.Classified 1642515544193197207 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 5610977, 41818934161] ⟨pr7, pr5610977, pr41818934161, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr8803 : Nat.Prime 8803 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr10159 : Nat.Prime 10159 := 
  lucas 3 [2, 3, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr1783818811 : Nat.Prime 1783818811 := 
  lucas 2 [2, 3, 3, 5, 1951, 10159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr1951, pr10159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64217477197 : Nat.Prime 64217477197 := 
  lucas 2 [2, 2, 3, 3, 1783818811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1783818811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr385304863183 : Nat.Prime 385304863183 := 
  lucas 3 [2, 3, 64217477197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr64217477197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1645041774640983457 : Extra.Classified 1645041774640983457 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 97, 8803, 385304863183] ⟨pr5, pr97, pr8803, pr385304863183, trivial⟩ (by decide +kernel)⟩
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr20717 : Nat.Prime 20717 := 
  lucas 2 [2, 2, 5179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr12953 : Nat.Prime 12953 := 
  lucas 3 [2, 2, 2, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr10110515963 : Nat.Prime 10110515963 := 
  lucas 2 [2, 383, 1019, 12953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr383, pr1019, pr12953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1646561594914207787 : Extra.Classified 1646561594914207787 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 1123, 20717, 10110515963] ⟨pr7, pr1123, pr20717, pr10110515963, trivial⟩ (by decide +kernel)⟩
theorem pr3433 : Nat.Prime 3433 := by norm_num
theorem pr36943 : Nat.Prime 36943 := 
  lucas 3 [2, 3, 47, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr591089 : Nat.Prime 591089 := 
  lucas 3 [2, 2, 2, 2, 36943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr36943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7669 : Nat.Prime 7669 := by norm_num
theorem pr7843248136207513 : Nat.Prime 7843248136207513 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 3433, 7669, 591089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr3433, pr7669, pr591089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78432481362075131 : Nat.Prime 78432481362075131 := 
  lucas 2 [2, 5, 7843248136207513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7843248136207513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1647082108603577783 : Extra.Classified 1647082108603577783 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 78432481362075131] ⟨pr3, pr7, pr78432481362075131, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr26017 : Nat.Prime 26017 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr26029 : Nat.Prime 26029 := 
  lucas 6 [2, 2, 3, 3, 3, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr138469 : Nat.Prime 138469 := 
  lucas 2 [2, 2, 3, 11, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1647082717688596637 : Extra.Classified 1647082717688596637 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 1171, 26017, 26029, 138469] ⟨pr3, pr5, pr1171, pr26017, pr26029, pr138469, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr27103 : Nat.Prime 27103 := 
  lucas 3 [2, 3, 4517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4993 : Nat.Prime 4993 := by norm_num
theorem pr19973 : Nat.Prime 19973 := 
  lucas 2 [2, 2, 4993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr49802196149 : Nat.Prime 49802196149 := 
  lucas 2 [2, 2, 23, 19973, 27103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr19973, pr27103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr597626353789 : Nat.Prime 597626353789 := 
  lucas 6 [2, 2, 3, 49802196149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr49802196149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1647765820645370177 : Nat.Prime 1647765820645370177 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 67, 643, 597626353789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr67, pr643, pr597626353789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1647765820645370689 : Extra.Classified 1647765820645370689 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1647765820645370177] ⟨pr1647765820645370177, trivial⟩ (by decide +kernel)⟩
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr9720839 : Nat.Prime 9720839 := 
  lucas 7 [2, 17, 43, 61, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr43, pr61, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr31147 : Nat.Prime 31147 := 
  lucas 2 [2, 3, 29, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8409691 : Nat.Prime 8409691 := 
  lucas 2 [2, 3, 3, 3, 5, 31147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr31147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84096911 : Nat.Prime 84096911 := 
  lucas 13 [2, 5, 8409691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr8409691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1648882437504539609 : Extra.Classified 1648882437504539609 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2017, 9720839, 84096911] ⟨pr2017, pr9720839, pr84096911, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr12641 : Nat.Prime 12641 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr106588913 : Nat.Prime 106588913 := 
  lucas 3 [2, 2, 2, 2, 17, 31, 12641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr31, pr12641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr213177827 : Nat.Prime 213177827 := 
  lucas 2 [2, 106588913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr106588913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr24097 : Nat.Prime 24097 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr674717 : Nat.Prime 674717 := 
  lucas 2 [2, 2, 7, 24097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr24097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr368395483 : Nat.Prime 368395483 := 
  lucas 2 [2, 3, 7, 13, 674717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr674717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1649208719393664277 : Extra.Classified 1649208719393664277 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 213177827, 368395483] ⟨pr3, pr7, pr213177827, pr368395483, trivial⟩ (by decide +kernel)⟩
theorem pr8387 : Nat.Prime 8387 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr30757 : Nat.Prime 30757 := 
  lucas 5 [2, 2, 3, 11, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1689420497 : Nat.Prime 1689420497 := 
  lucas 3 [2, 2, 2, 2, 3433, 30757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3433, pr30757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr5619012573023 : Nat.Prime 5619012573023 := 
  lucas 5 [2, 1663, 1689420497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1663, pr1689420497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1649433045748036567 : Extra.Classified 1649433045748036567 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 7, 8387, 5619012573023] ⟨pr5, pr7, pr8387, pr5619012573023, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr3319 : Nat.Prime 3319 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr663203 : Nat.Prime 663203 := 
  lucas 2 [2, 223, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13264061 : Nat.Prime 13264061 := 
  lucas 3 [2, 2, 5, 663203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr663203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8863 : Nat.Prime 8863 := by norm_num
theorem pr235118745287 : Nat.Prime 235118745287 := 
  lucas 5 [2, 8863, 13264061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8863, pr13264061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3291662434019 : Nat.Prime 3291662434019 := 
  lucas 2 [2, 7, 235118745287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr235118745287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1649679170394876403 : Extra.Classified 1649679170394876403 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [151, 3319, 3291662434019] ⟨pr151, pr3319, pr3291662434019, trivial⟩ (by decide +kernel)⟩
theorem pr29437 : Nat.Prime 29437 := 
  lucas 2 [2, 2, 3, 11, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883111 : Nat.Prime 883111 := 
  lucas 3 [2, 3, 5, 29437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3323 : Nat.Prime 3323 := by norm_num
theorem pr305717 : Nat.Prime 305717 := 
  lucas 2 [2, 2, 23, 3323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr3323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1018037611 : Nat.Prime 1018037611 := 
  lucas 10 [2, 3, 3, 5, 37, 305717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr37, pr305717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623039017933 : Nat.Prime 623039017933 := 
  lucas 2 [2, 2, 3, 3, 17, 1018037611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr1018037611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1650637830497521457 : Extra.Classified 1650637830497521457 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [3, 883111, 623039017933] ⟨pr3, pr883111, pr623039017933, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr12647 : Nat.Prime 12647 := 
  lucas 5 [2, 6323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5879 : Nat.Prime 5879 := by norm_num
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr3130399 : Nat.Prime 3130399 := 
  lucas 6 [2, 3, 3, 61, 2851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr61, pr2851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91703708041253879 : Nat.Prime 91703708041253879 := 
  lucas 7 [2, 197, 5879, 12647, 3130399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr5879, pr12647, pr3130399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1650666744742569823 : Nat.Prime 1650666744742569823 := 
  lucas 3 [2, 3, 3, 91703708041253879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr91703708041253879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1650666744742569887 : Extra.Classified 1650666744742569887 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1650666744742569823] ⟨pr1650666744742569823, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr16208141 : Nat.Prime 16208141 := 
  lucas 2 [2, 2, 5, 13, 17, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr17, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr26479 : Nat.Prime 26479 := 
  lucas 3 [2, 3, 3, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr264791 : Nat.Prime 264791 := 
  lucas 7 [2, 5, 26479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr26479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78608056820433797 : Nat.Prime 78608056820433797 := 
  lucas 2 [2, 2, 19, 241, 264791, 16208141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr241, pr264791, pr16208141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1650769193229109753 : Extra.Classified 1650769193229109753 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 78608056820433797] ⟨pr3, pr7, pr78608056820433797, trivial⟩ (by decide +kernel)⟩
theorem pr3251 : Nat.Prime 3251 := by norm_num
theorem pr117037 : Nat.Prime 117037 := 
  lucas 2 [2, 2, 3, 3, 3251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244517913733 : Nat.Prime 244517913733 := 
  lucas 2 [2, 2, 3, 151, 1153, 117037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr151, pr1153, pr117037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1650871252695330157 : Extra.Classified 1650871252695330157 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 23, 8387, 244517913733] ⟨pr5, pr7, pr23, pr8387, pr244517913733, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr483247 : Nat.Prime 483247 := 
  lucas 3 [2, 3, 3, 3, 3, 19, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr19, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr18443 : Nat.Prime 18443 := 
  lucas 2 [2, 9221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr221317 : Nat.Prime 221317 := 
  lucas 5 [2, 2, 3, 18443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr18443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17708901073 : Nat.Prime 17708901073 := 
  lucas 5 [2, 2, 2, 2, 3, 1667, 221317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1667, pr221317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1651650250147042079 : Extra.Classified 1651650250147042079 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [193, 483247, 17708901073] ⟨pr193, pr483247, pr17708901073, trivial⟩ (by decide +kernel)⟩
theorem pr9521 : Nat.Prime 9521 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr54326827 : Nat.Prime 54326827 := 
  lucas 2 [2, 3, 3, 317, 9521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr317, pr9521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217307309 : Nat.Prime 217307309 := 
  lucas 2 [2, 2, 54326827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr54326827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73449870443 : Nat.Prime 73449870443 := 
  lucas 2 [2, 13, 13, 217307309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr217307309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr235961381291659651 : Nat.Prime 235961381291659651 := 
  lucas 11 [2, 3, 3, 5, 5, 11, 11, 59, 73449870443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr11, pr11, pr59, pr73449870443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1651729669041633941 : Extra.Classified 1651729669041633941 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 235961381291659651] ⟨pr7, pr235961381291659651, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1637837353191566641, 1638471984406394827, 1638891831993143879, 1639733907062343991, 1640184450923093681, 1640416312610215583, 1640759112079856399, 1640977060647682073, 1642515544193197207, 1645041774640983457, 1646561594914207787, 1647082108603577783, 1647082717688596637, 1647765820645370689, 1648882437504539609, 1649208719393664277, 1649433045748036567, 1649679170394876403, 1650637830497521457, 1650666744742569887, 1650769193229109753, 1650871252695330157, 1651650250147042079, 1651729669041633941]
theorem checked : Safe Extra.Classified entries :=
  cons item1637837353191566641 (
  cons item1638471984406394827 (
  cons item1638891831993143879 (
  cons item1639733907062343991 (
  cons item1640184450923093681 (
  cons item1640416312610215583 (
  cons item1640759112079856399 (
  cons item1640977060647682073 (
  cons item1642515544193197207 (
  cons item1645041774640983457 (
  cons item1646561594914207787 (
  cons item1647082108603577783 (
  cons item1647082717688596637 (
  cons item1647765820645370689 (
  cons item1648882437504539609 (
  cons item1649208719393664277 (
  cons item1649433045748036567 (
  cons item1649679170394876403 (
  cons item1650637830497521457 (
  cons item1650666744742569887 (
  cons item1650769193229109753 (
  cons item1650871252695330157 (
  cons item1651650250147042079 (
  cons item1651729669041633941 (nil))))))))))))))))))))))))
end Sieve.Check15b97
