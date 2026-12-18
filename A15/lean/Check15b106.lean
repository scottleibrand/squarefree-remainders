import Extra
namespace Sieve.Check15b106
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr3187 : Nat.Prime 3187 := by norm_num
theorem pr57367 : Nat.Prime 57367 := 
  lucas 3 [2, 3, 3, 3187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2700264691 : Nat.Prime 2700264691 := 
  lucas 2 [2, 3, 3, 5, 523, 57367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr523, pr57367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43204235057 : Nat.Prime 43204235057 := 
  lucas 3 [2, 2, 2, 2, 2700264691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2700264691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr11864747031353341 : Nat.Prime 11864747031353341 := 
  lucas 2 [2, 2, 3, 5, 23, 199, 43204235057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr199, pr43204235057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1767847307671649857 : Extra.Classified 1767847307671649857 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [149, 11864747031353341] ⟨pr149, pr11864747031353341, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr16631 : Nat.Prime 16631 := 
  lucas 19 [2, 5, 1663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr611101 : Nat.Prime 611101 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 7, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9877004108773579 : Nat.Prime 9877004108773579 := 
  lucas 3 [2, 3, 3, 3, 3, 7, 857, 16631, 611101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr857, pr16631, pr611101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1767983735470470673 : Extra.Classified 1767983735470470673 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [179, 9877004108773579] ⟨pr179, pr9877004108773579, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6823 : Nat.Prime 6823 := by norm_num
theorem pr40939 : Nat.Prime 40939 := 
  lucas 2 [2, 3, 6823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr736903 : Nat.Prime 736903 := 
  lucas 6 [2, 3, 3, 40939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr40939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172435303 : Nat.Prime 172435303 := 
  lucas 5 [2, 3, 3, 13, 736903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr736903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr933403675868999 : Nat.Prime 933403675868999 := 
  lucas 11 [2, 41, 251, 263, 172435303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr251, pr263, pr172435303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1768799965771754129 : Extra.Classified 1768799965771754129 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 379, 933403675868999] ⟨pr5, pr379, pr933403675868999, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr3359 : Nat.Prime 3359 := by norm_num
theorem pr5683 : Nat.Prime 5683 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr27127 : Nat.Prime 27127 := 
  lucas 3 [2, 3, 3, 11, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1769108438128956241 : Extra.Classified 1769108438128956241 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 17, 19, 1511, 3359, 5683, 27127] ⟨pr7, pr17, pr19, pr1511, pr3359, pr5683, pr27127, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr30103 : Nat.Prime 30103 := 
  lucas 3 [2, 3, 29, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75137089 : Nat.Prime 75137089 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 13, 30103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr30103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5419 : Nat.Prime 5419 := by norm_num
theorem pr2413691224005049 : Nat.Prime 2413691224005049 := 
  lucas 11 [2, 2, 2, 3, 13, 19, 5419, 75137089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr19, pr5419, pr75137089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1769235667195700981 : Extra.Classified 1769235667195700981 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [733, 2413691224005049] ⟨pr733, pr2413691224005049, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr150743 : Nat.Prime 150743 := 
  lucas 5 [2, 23, 29, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr29, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr301487 : Nat.Prime 301487 := 
  lucas 5 [2, 150743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr150743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr10211 : Nat.Prime 10211 := 
  lucas 6 [2, 5, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr510551 : Nat.Prime 510551 := 
  lucas 41 [2, 5, 5, 10211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr10211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15316531 : Nat.Prime 15316531 := 
  lucas 2 [2, 3, 5, 510551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr510551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr428862869 : Nat.Prime 428862869 := 
  lucas 2 [2, 2, 7, 15316531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr15316531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1769423694374188057 : Extra.Classified 1769423694374188057 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 17, 23, 301487, 428862869] ⟨pr5, pr7, pr17, pr23, pr301487, pr428862869, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr56821 : Nat.Prime 56821 := 
  lucas 6 [2, 2, 3, 5, 947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7883 : Nat.Prime 7883 := by norm_num
theorem pr15767 : Nat.Prime 15767 := 
  lucas 5 [2, 7883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94603 : Nat.Prime 94603 := 
  lucas 5 [2, 3, 15767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr15767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16460923 : Nat.Prime 16460923 := 
  lucas 5 [2, 3, 29, 94603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr94603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29037068173 : Nat.Prime 29037068173 := 
  lucas 5 [2, 2, 3, 3, 7, 7, 16460923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr16460923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1770359063956069441 : Extra.Classified 1770359063956069441 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [29, 37, 56821, 29037068173] ⟨pr29, pr37, pr56821, pr29037068173, trivial⟩ (by decide +kernel)⟩
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr72159037 : Nat.Prime 72159037 := 
  lucas 6 [2, 2, 3, 19, 191, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr191, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr12985981 : Nat.Prime 12985981 := 
  lucas 11 [2, 2, 3, 5, 7, 7, 7, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7, pr7, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3506214871 : Nat.Prime 3506214871 := 
  lucas 17 [2, 3, 3, 3, 5, 12985981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr12985981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1771035620245090973 : Extra.Classified 1771035620245090973 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 72159037, 3506214871] ⟨pr7, pr72159037, pr3506214871, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr12959 : Nat.Prime 12959 := 
  lucas 7 [2, 11, 19, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25919 : Nat.Prime 25919 := 
  lucas 11 [2, 12959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3250605467 : Nat.Prime 3250605467 := 
  lucas 2 [2, 73, 859, 25919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr859, pr25919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr314008488112201 : Nat.Prime 314008488112201 := 
  lucas 19 [2, 2, 2, 3, 5, 5, 7, 23, 3250605467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr7, pr23, pr3250605467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1772577915393375157 : Extra.Classified 1772577915393375157 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 1129, 314008488112201] ⟨pr5, pr1129, pr314008488112201, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr17858531527 : Nat.Prime 17858531527 := 
  lucas 3 [2, 3, 11, 113, 647, 3701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr113, pr647, pr3701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4751 : Nat.Prime 4751 := by norm_num
theorem pr41235099276401623 : Nat.Prime 41235099276401623 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 4751, 17858531527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr4751, pr17858531527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1773109268885286173 : Extra.Classified 1773109268885286173 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [43, 41235099276401623] ⟨pr43, pr41235099276401623, trivial⟩ (by decide +kernel)⟩
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr86939 : Nat.Prime 86939 := 
  lucas 2 [2, 17, 2557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1427403450673 : Nat.Prime 1427403450673 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 113, 1009, 86939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr113, pr1009, pr86939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31402875914807 : Nat.Prime 31402875914807 := 
  lucas 5 [2, 11, 1427403450673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1427403450673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15701437957403501 : Nat.Prime 15701437957403501 := 
  lucas 2 [2, 2, 5, 5, 5, 31402875914807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr31402875914807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1774262489186595629 : Extra.Classified 1774262489186595629 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [113, 15701437957403501] ⟨pr113, pr15701437957403501, trivial⟩ (by decide +kernel)⟩
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr47569 : Nat.Prime 47569 := 
  lucas 17 [2, 2, 2, 2, 3, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1046519 : Nat.Prime 1046519 := 
  lucas 11 [2, 11, 47569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr47569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr37783 : Nat.Prime 37783 := 
  lucas 3 [2, 3, 3, 2099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3400471 : Nat.Prime 3400471 := 
  lucas 7 [2, 3, 3, 5, 37783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr37783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8487575617 : Nat.Prime 8487575617 := 
  lucas 15 [2, 2, 2, 2, 2, 2, 3, 13, 3400471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr3400471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr339503024681 : Nat.Prime 339503024681 := 
  lucas 3 [2, 2, 2, 5, 8487575617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr8487575617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1776481829430677707 : Extra.Classified 1776481829430677707 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 1046519, 339503024681] ⟨pr5, pr1046519, pr339503024681, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr350351 : Nat.Prime 350351 := 
  lucas 7 [2, 5, 5, 7, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91091261 : Nat.Prime 91091261 := 
  lucas 2 [2, 2, 5, 13, 350351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr350351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr592549611631613287 : Nat.Prime 592549611631613287 := 
  lucas 5 [2, 3, 7, 17, 103, 197, 449, 91091261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr103, pr197, pr449, pr91091261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1777648834894843957 : Extra.Classified 1777648834894843957 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 592549611631613287] ⟨pr3, pr592549611631613287, trivial⟩ (by decide +kernel)⟩
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr26431 : Nat.Prime 26431 := 
  lucas 3 [2, 3, 5, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11365331 : Nat.Prime 11365331 := 
  lucas 10 [2, 5, 43, 26431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr26431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22730663 : Nat.Prime 22730663 := 
  lucas 5 [2, 11365331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11365331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr75641 : Nat.Prime 75641 := 
  lucas 3 [2, 2, 2, 5, 31, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr31, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9403 : Nat.Prime 9403 := by norm_num
theorem pr1422504647 : Nat.Prime 1422504647 := 
  lucas 5 [2, 9403, 75641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9403, pr75641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1778396056079019239 : Extra.Classified 1778396056079019239 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 11, 22730663, 1422504647] ⟨pr5, pr11, pr22730663, pr1422504647, trivial⟩ (by decide +kernel)⟩
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr106759 : Nat.Prime 106759 := 
  lucas 6 [2, 3, 3, 3, 3, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr11242639 : Nat.Prime 11242639 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 3, 11, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr11, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44970557 : Nat.Prime 44970557 := 
  lucas 2 [2, 2, 11242639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11242639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1411497438260323 : Nat.Prime 1411497438260323 := 
  lucas 2 [2, 3, 7, 7, 106759, 44970557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr106759, pr44970557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84689846295619381 : Nat.Prime 84689846295619381 := 
  lucas 2 [2, 2, 3, 5, 1411497438260323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1411497438260323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1778486772208007009 : Extra.Classified 1778486772208007009 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 84689846295619381] ⟨pr3, pr7, pr84689846295619381, trivial⟩ (by decide +kernel)⟩
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr101063 : Nat.Prime 101063 := 
  lucas 7 [2, 13, 13, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202127 : Nat.Prime 202127 := 
  lucas 5 [2, 101063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr401828477 : Nat.Prime 401828477 := 
  lucas 2 [2, 2, 7, 71, 202127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr71, pr202127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3214627817 : Nat.Prime 3214627817 := 
  lucas 3 [2, 2, 2, 401828477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr401828477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1778519228635000777 : Extra.Classified 1778519228635000777 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 31, 907, 937, 3214627817] ⟨pr3, pr7, pr31, pr907, pr937, pr3214627817, trivial⟩ (by decide +kernel)⟩
theorem pr72169 : Nat.Prime 72169 := 
  lucas 7 [2, 2, 2, 3, 31, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr7413761 : Nat.Prime 7413761 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14827523 : Nat.Prime 14827523 := 
  lucas 2 [2, 7413761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7413761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr33124686383 : Nat.Prime 33124686383 := 
  lucas 5 [2, 1117, 14827523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1117, pr14827523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24644766668953 : Nat.Prime 24644766668953 := 
  lucas 5 [2, 2, 2, 3, 31, 33124686383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr33124686383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1778588165731669121 : Extra.Classified 1778588165731669121 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [72169, 24644766668953] ⟨pr72169, pr24644766668953, trivial⟩ (by decide +kernel)⟩
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr11273 : Nat.Prime 11273 := 
  lucas 3 [2, 2, 2, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr21609742969 : Nat.Prime 21609742969 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 149, 149, 1229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr149, pr149, pr1229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr14348869331417 : Nat.Prime 14348869331417 := 
  lucas 3 [2, 2, 2, 83, 21609742969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83, pr21609742969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1779302843703704299 : Extra.Classified 1779302843703704299 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 11273, 14348869331417] ⟨pr11, pr11273, pr14348869331417, trivial⟩ (by decide +kernel)⟩
theorem pr9479 : Nat.Prime 9479 := by norm_num
theorem pr18959 : Nat.Prime 18959 := 
  lucas 13 [2, 9479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr26557 : Nat.Prime 26557 := 
  lucas 2 [2, 2, 3, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr12227 : Nat.Prime 12227 := 
  lucas 2 [2, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48418921 : Nat.Prime 48418921 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 11, 12227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr12227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1779641019464845027 : Extra.Classified 1779641019464845027 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [73, 18959, 26557, 48418921] ⟨pr73, pr18959, pr26557, pr48418921, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr4201 : Nat.Prime 4201 := by norm_num
theorem pr6151 : Nat.Prime 6151 := by norm_num
theorem pr2894119313 : Nat.Prime 2894119313 := 
  lucas 3 [2, 2, 2, 2, 7, 4201, 6151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr4201, pr6151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1779730385665760977 : Extra.Classified 1779730385665760977 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 17, 1171, 1471, 2894119313] ⟨pr3, pr7, pr17, pr1171, pr1471, pr2894119313, trivial⟩ (by decide +kernel)⟩
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr18503 : Nat.Prime 18503 := 
  lucas 5 [2, 11, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr15193 : Nat.Prime 15193 := 
  lucas 5 [2, 2, 2, 3, 3, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr818610022049 : Nat.Prime 818610022049 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 13, 15193, 18503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr13, pr15193, pr18503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr148987024012919 : Nat.Prime 148987024012919 := 
  lucas 7 [2, 7, 13, 818610022049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr818610022049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1780245949930373227 : Extra.Classified 1780245949930373227 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 569, 148987024012919] ⟨pr3, pr7, pr569, pr148987024012919, trivial⟩ (by decide +kernel)⟩
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr6849701 : Nat.Prime 6849701 := 
  lucas 2 [2, 2, 5, 5, 11, 13, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr13, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7583 : Nat.Prime 7583 := by norm_num
theorem pr7151068034664709 : Nat.Prime 7151068034664709 := 
  lucas 10 [2, 2, 3, 7, 11, 149, 7583, 6849701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr149, pr7583, pr6849701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1780615940631512573 : Extra.Classified 1780615940631512573 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 83, 7151068034664709] ⟨pr3, pr83, pr7151068034664709, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr4258026433 : Nat.Prime 4258026433 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 11, 23, 61, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr23, pr61, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25548158599 : Nat.Prime 25548158599 := 
  lucas 3 [2, 3, 4258026433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4258026433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr306577903189 : Nat.Prime 306577903189 := 
  lucas 6 [2, 2, 3, 25548158599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr25548158599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1780853709557004673 : Extra.Classified 1780853709557004673 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 19, 101, 1009, 306577903189] ⟨pr3, pr19, pr101, pr1009, pr306577903189, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr19081 : Nat.Prime 19081 := 
  lucas 17 [2, 2, 2, 3, 3, 5, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2595017 : Nat.Prime 2595017 := 
  lucas 3 [2, 2, 2, 17, 19081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr19081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr114180749 : Nat.Prime 114180749 := 
  lucas 2 [2, 2, 11, 2595017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr2595017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr24401019572833303 : Nat.Prime 24401019572833303 := 
  lucas 3 [2, 3, 3, 7, 17, 19, 59, 89, 114180749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr19, pr59, pr89, pr114180749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1781274428816831183 : Extra.Classified 1781274428816831183 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [73, 24401019572833303] ⟨pr73, pr24401019572833303, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1767847307671649857, 1767983735470470673, 1768799965771754129, 1769108438128956241, 1769235667195700981, 1769423694374188057, 1770359063956069441, 1771035620245090973, 1772577915393375157, 1773109268885286173, 1774262489186595629, 1776481829430677707, 1777648834894843957, 1778396056079019239, 1778486772208007009, 1778519228635000777, 1778588165731669121, 1779302843703704299, 1779641019464845027, 1779730385665760977, 1780245949930373227, 1780615940631512573, 1780853709557004673, 1781274428816831183]
theorem checked : Safe Extra.Classified entries :=
  cons item1767847307671649857 (
  cons item1767983735470470673 (
  cons item1768799965771754129 (
  cons item1769108438128956241 (
  cons item1769235667195700981 (
  cons item1769423694374188057 (
  cons item1770359063956069441 (
  cons item1771035620245090973 (
  cons item1772577915393375157 (
  cons item1773109268885286173 (
  cons item1774262489186595629 (
  cons item1776481829430677707 (
  cons item1777648834894843957 (
  cons item1778396056079019239 (
  cons item1778486772208007009 (
  cons item1778519228635000777 (
  cons item1778588165731669121 (
  cons item1779302843703704299 (
  cons item1779641019464845027 (
  cons item1779730385665760977 (
  cons item1780245949930373227 (
  cons item1780615940631512573 (
  cons item1780853709557004673 (
  cons item1781274428816831183 (nil))))))))))))))))))))))))
end Sieve.Check15b106
