import Extra
namespace Sieve.Check15b126
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr8297 : Nat.Prime 8297 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr350266153 : Nat.Prime 350266153 := 
  lucas 5 [2, 2, 2, 3, 1759, 8297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1759, pr8297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr7840357568753 : Nat.Prime 7840357568753 := 
  lucas 3 [2, 2, 2, 2, 1399, 350266153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1399, pr350266153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2073311995838614121 : Extra.Classified 2073311995838614121 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 181, 487, 7840357568753] ⟨pr3, pr181, pr487, pr7840357568753, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr32561 : Nat.Prime 32561 := 
  lucas 6 [2, 2, 2, 2, 5, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260489 : Nat.Prime 260489 := 
  lucas 3 [2, 2, 2, 32561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr32561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2120901439 : Nat.Prime 2120901439 := 
  lucas 13 [2, 3, 23, 59, 260489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr59, pr260489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45747844039231 : Nat.Prime 45747844039231 := 
  lucas 6 [2, 3, 5, 719, 2120901439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr719, pr2120901439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2074161500894696357 : Extra.Classified 2074161500894696357 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 127, 45747844039231] ⟨pr3, pr7, pr17, pr127, pr45747844039231, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr128239 : Nat.Prime 128239 := 
  lucas 3 [2, 3, 11, 29, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr3225769 : Nat.Prime 3225769 := 
  lucas 22 [2, 2, 2, 3, 7, 7, 13, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr13, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2074263667251483737 : Extra.Classified 2074263667251483737 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 17, 29, 1453, 128239, 3225769] ⟨pr7, pr17, pr29, pr1453, pr128239, pr3225769, trivial⟩ (by decide +kernel)⟩
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr12911 : Nat.Prime 12911 := 
  lucas 23 [2, 5, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr13619 : Nat.Prime 13619 := 
  lucas 2 [2, 11, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr144817 : Nat.Prime 144817 := 
  lucas 11 [2, 2, 2, 2, 3, 7, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr176097473 : Nat.Prime 176097473 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 144817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr144817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2074593570385692127 : Extra.Classified 2074593570385692127 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [67, 12911, 13619, 176097473] ⟨pr67, pr12911, pr13619, pr176097473, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr9706681 : Nat.Prime 9706681 := 
  lucas 14 [2, 2, 2, 3, 3, 5, 59, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr59, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5981 : Nat.Prime 5981 := by norm_num
theorem pr116111318123 : Nat.Prime 116111318123 := 
  lucas 2 [2, 5981, 9706681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5981, pr9706681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96372394042091 : Nat.Prime 96372394042091 := 
  lucas 2 [2, 5, 83, 116111318123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr83, pr116111318123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr578234364252547 : Nat.Prime 578234364252547 := 
  lucas 2 [2, 3, 96372394042091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr96372394042091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2075283133302395279 : Extra.Classified 2075283133302395279 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [37, 97, 578234364252547] ⟨pr37, pr97, pr578234364252547, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr601785083 : Nat.Prime 601785083 := 
  lucas 2 [2, 31, 157, 211, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr157, pr211, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4802244962341 : Nat.Prime 4802244962341 := 
  lucas 2 [2, 2, 3, 5, 7, 19, 601785083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr19, pr601785083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2075986485995206691 : Extra.Classified 2075986485995206691 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 31, 2789, 4802244962341] ⟨pr5, pr31, pr2789, pr4802244962341, trivial⟩ (by decide +kernel)⟩
theorem pr45361 : Nat.Prime 45361 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr89591 : Nat.Prime 89591 := 
  lucas 13 [2, 5, 17, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr537547 : Nat.Prime 537547 := 
  lucas 2 [2, 3, 89591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3225283 : Nat.Prime 3225283 := 
  lucas 2 [2, 3, 537547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr537547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32936589997 : Nat.Prime 32936589997 := 
  lucas 5 [2, 2, 3, 23, 37, 3225283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr37, pr3225283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45781860095831 : Nat.Prime 45781860095831 := 
  lucas 29 [2, 5, 139, 32936589997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr139, pr32936589997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2076710955806998183 : Extra.Classified 2076710955806998183 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [45361, 45781860095831] ⟨pr45361, pr45781860095831, trivial⟩ (by decide +kernel)⟩
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr253907 : Nat.Prime 253907 := 
  lucas 2 [2, 79, 1607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr1607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79726799 : Nat.Prime 79726799 := 
  lucas 11 [2, 157, 253907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157, pr253907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10303 : Nat.Prime 10303 := 
  lucas 3 [2, 3, 17, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26051403379 : Nat.Prime 26051403379 := 
  lucas 3 [2, 3, 7, 11, 13, 421, 10303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr13, pr421, pr10303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2076995000865453853 : Extra.Classified 2076995000865453853 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [79726799, 26051403379] ⟨pr79726799, pr26051403379, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr9491 : Nat.Prime 9491 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr723290129 : Nat.Prime 723290129 := 
  lucas 6 [2, 2, 2, 2, 11, 433, 9491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr433, pr9491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409831 : Nat.Prime 409831 := 
  lucas 11 [2, 3, 5, 19, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9485654939462369 : Nat.Prime 9485654939462369 := 
  lucas 3 [2, 2, 2, 2, 2, 409831, 723290129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr409831, pr723290129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2077358431742258827 : Extra.Classified 2077358431742258827 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 73, 9485654939462369] ⟨pr3, pr73, pr9485654939462369, trivial⟩ (by decide +kernel)⟩
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr11273 : Nat.Prime 11273 := 
  lucas 3 [2, 2, 2, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr1086347 : Nat.Prime 1086347 := 
  lucas 2 [2, 281, 1933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr281, pr1933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65180821 : Nat.Prime 65180821 := 
  lucas 2 [2, 2, 3, 5, 1086347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1086347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59358741792424273 : Nat.Prime 59358741792424273 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 11, 17, 11273, 65180821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr17, pr11273, pr65180821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2077555962734849587 : Extra.Classified 2077555962734849587 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 7, 59358741792424273] ⟨pr5, pr7, pr59358741792424273, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr17761 : Nat.Prime 17761 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17791 : Nat.Prime 17791 := 
  lucas 3 [2, 3, 5, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2077850712973230749 : Extra.Classified 2077850712973230749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 13, 151, 269, 593, 17761, 17791] ⟨pr3, pr7, pr13, pr151, pr269, pr593, pr17761, pr17791, trivial⟩ (by decide +kernel)⟩
theorem pr9277 : Nat.Prime 9277 := by norm_num
theorem pr55663 : Nat.Prime 55663 := 
  lucas 3 [2, 3, 9277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6902213 : Nat.Prime 6902213 := 
  lucas 2 [2, 2, 31, 55663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr55663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7499 : Nat.Prime 7499 := by norm_num
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr98953357294562009 : Nat.Prime 98953357294562009 := 
  lucas 3 [2, 2, 2, 7, 7, 4877, 7499, 6902213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr4877, pr7499, pr6902213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2078020503185804237 : Extra.Classified 2078020503185804237 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 98953357294562009] ⟨pr3, pr7, pr98953357294562009, trivial⟩ (by decide +kernel)⟩
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr19753 : Nat.Prime 19753 := 
  lucas 5 [2, 2, 2, 3, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr78977 : Nat.Prime 78977 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3001127 : Nat.Prime 3001127 := 
  lucas 5 [2, 19, 78977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr78977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240090161 : Nat.Prime 240090161 := 
  lucas 3 [2, 2, 2, 2, 5, 3001127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr3001127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10522191395987 : Nat.Prime 10522191395987 := 
  lucas 2 [2, 17, 1289, 240090161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1289, pr240090161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr415689693289862423 : Nat.Prime 415689693289862423 := 
  lucas 5 [2, 19753, 10522191395987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19753, pr10522191395987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2078448466449328499 : Extra.Classified 2078448466449328499 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 415689693289862423] ⟨pr5, pr415689693289862423, trivial⟩ (by decide +kernel)⟩
theorem pr30859 : Nat.Prime 30859 := 
  lucas 2 [2, 3, 37, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1666387 : Nat.Prime 1666387 := 
  lucas 3 [2, 3, 3, 3, 30859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr30859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr176637023 : Nat.Prime 176637023 := 
  lucas 5 [2, 53, 1666387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr1666387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr117776677 : Nat.Prime 117776677 := 
  lucas 2 [2, 2, 3, 79, 283, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr283, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11777667701 : Nat.Prime 11777667701 := 
  lucas 2 [2, 2, 5, 5, 117776677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr117776677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2080372160587894139 : Extra.Classified 2080372160587894139 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [176637023, 11777667701] ⟨pr176637023, pr11777667701, trivial⟩ (by decide +kernel)⟩
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr254857 : Nat.Prime 254857 := 
  lucas 10 [2, 2, 2, 3, 7, 37, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr37, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr13597 : Nat.Prime 13597 := 
  lucas 5 [2, 2, 3, 11, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr700626217 : Nat.Prime 700626217 := 
  lucas 5 [2, 2, 2, 3, 19, 113, 13597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr113, pr13597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2802504869 : Nat.Prime 2802504869 := 
  lucas 2 [2, 2, 700626217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr700626217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2080575245640509237 : Extra.Classified 2080575245640509237 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 971, 254857, 2802504869] ⟨pr3, pr971, pr254857, pr2802504869, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr25229 : Nat.Prime 25229 := 
  lucas 2 [2, 2, 7, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50459 : Nat.Prime 50459 := 
  lucas 2 [2, 25229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3431213 : Nat.Prime 3431213 := 
  lucas 2 [2, 2, 17, 50459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr50459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr261059 : Nat.Prime 261059 := 
  lucas 2 [2, 7, 29, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2088473 : Nat.Prime 2088473 := 
  lucas 3 [2, 2, 2, 261059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr261059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4176947 : Nat.Prime 4176947 := 
  lucas 2 [2, 2088473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2088473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2080618687881576067 : Extra.Classified 2080618687881576067 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 223, 3431213, 4176947] ⟨pr3, pr7, pr31, pr223, pr3431213, pr4176947, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr4903 : Nat.Prime 4903 := by norm_num
theorem pr16974187 : Nat.Prime 16974187 := 
  lucas 2 [2, 3, 577, 4903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr577, pr4903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr599442055970041 : Nat.Prime 599442055970041 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 5, 19, 1721, 16974187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr19, pr1721, pr16974187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9591072895520657 : Nat.Prime 9591072895520657 := 
  lucas 3 [2, 2, 2, 2, 599442055970041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr599442055970041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2081262818327984617 : Extra.Classified 2081262818327984617 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 31, 9591072895520657] ⟨pr7, pr31, pr9591072895520657, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr33751 : Nat.Prime 33751 := 
  lucas 6 [2, 3, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr947783 : Nat.Prime 947783 := 
  lucas 7 [2, 11, 67, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr67, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2081355721053293497 : Extra.Classified 2081355721053293497 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 31, 89, 1123, 33751, 947783] ⟨pr3, pr7, pr31, pr89, pr1123, pr33751, pr947783, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr118253 : Nat.Prime 118253 := 
  lucas 3 [2, 2, 17, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236507 : Nat.Prime 236507 := 
  lucas 2 [2, 118253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr118253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr508490051 : Nat.Prime 508490051 := 
  lucas 2 [2, 5, 5, 43, 236507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr43, pr236507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr909693786139511 : Nat.Prime 909693786139511 := 
  lucas 14 [2, 5, 29, 31, 199, 508490051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr31, pr199, pr508490051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2082289076473340687 : Extra.Classified 2082289076473340687 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 109, 909693786139511] ⟨pr3, pr7, pr109, pr909693786139511, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr19013 : Nat.Prime 19013 := 
  lucas 2 [2, 2, 7, 7, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr153216967 : Nat.Prime 153216967 := 
  lucas 3 [2, 3, 7, 997, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr997, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2083910803941982709 : Extra.Classified 2083910803941982709 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 173, 827, 19013, 153216967] ⟨pr5, pr173, pr827, pr19013, pr153216967, trivial⟩ (by decide +kernel)⟩
theorem pr28867 : Nat.Prime 28867 := 
  lucas 3 [2, 3, 17, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr212561 : Nat.Prime 212561 := 
  lucas 3 [2, 2, 2, 2, 5, 2657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr2657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34933550107 : Nat.Prime 34933550107 := 
  lucas 2 [2, 3, 7, 7, 13, 43, 212561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr13, pr43, pr212561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2084418176870437571 : Extra.Classified 2084418176870437571 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 13, 53, 28867, 34933550107] ⟨pr3, pr13, pr53, pr28867, pr34933550107, trivial⟩ (by decide +kernel)⟩
theorem pr22303 : Nat.Prime 22303 := 
  lucas 6 [2, 3, 3, 3, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr738401 : Nat.Prime 738401 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 5, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1476803 : Nat.Prime 1476803 := 
  lucas 2 [2, 738401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr738401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr41887 : Nat.Prime 41887 := 
  lucas 3 [2, 3, 3, 13, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123717694523 : Nat.Prime 123717694523 := 
  lucas 2 [2, 41887, 1476803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41887, pr1476803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4453837002829 : Nat.Prime 4453837002829 := 
  lucas 2 [2, 2, 3, 3, 123717694523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr123717694523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2086012460156003023 : Extra.Classified 2086012460156003023 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 22303, 4453837002829] ⟨pr3, pr7, pr22303, pr4453837002829, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2546563 : Nat.Prime 2546563 := 
  lucas 3 [2, 3, 37, 11471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr11471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86583143 : Nat.Prime 86583143 := 
  lucas 5 [2, 17, 2546563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr2546563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr475514621357 : Nat.Prime 475514621357 := 
  lucas 2 [2, 2, 1373, 86583143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1373, pr86583143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1350461524653881 : Nat.Prime 1350461524653881 := 
  lucas 6 [2, 2, 2, 5, 71, 475514621357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr71, pr475514621357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2086463055590246657 : Extra.Classified 2086463055590246657 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 103, 1350461524653881] ⟨pr3, pr5, pr103, pr1350461524653881, trivial⟩ (by decide +kernel)⟩
theorem pr5309 : Nat.Prime 5309 := by norm_num
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr345811 : Nat.Prime 345811 := 
  lucas 3 [2, 3, 5, 11527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr906517 : Nat.Prime 906517 := 
  lucas 2 [2, 2, 3, 3, 13, 13, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr13, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131036124019967 : Nat.Prime 131036124019967 := 
  lucas 10 [2, 11, 19, 345811, 906517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr345811, pr906517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2087012347266014921 : Extra.Classified 2087012347266014921 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5309, 131036124019967] ⟨pr3, pr5309, pr131036124019967, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2073311995838614121, 2074161500894696357, 2074263667251483737, 2074593570385692127, 2075283133302395279, 2075986485995206691, 2076710955806998183, 2076995000865453853, 2077358431742258827, 2077555962734849587, 2077850712973230749, 2078020503185804237, 2078448466449328499, 2080372160587894139, 2080575245640509237, 2080618687881576067, 2081262818327984617, 2081355721053293497, 2082289076473340687, 2083910803941982709, 2084418176870437571, 2086012460156003023, 2086463055590246657, 2087012347266014921]
theorem checked : Safe Extra.Classified entries :=
  cons item2073311995838614121 (
  cons item2074161500894696357 (
  cons item2074263667251483737 (
  cons item2074593570385692127 (
  cons item2075283133302395279 (
  cons item2075986485995206691 (
  cons item2076710955806998183 (
  cons item2076995000865453853 (
  cons item2077358431742258827 (
  cons item2077555962734849587 (
  cons item2077850712973230749 (
  cons item2078020503185804237 (
  cons item2078448466449328499 (
  cons item2080372160587894139 (
  cons item2080575245640509237 (
  cons item2080618687881576067 (
  cons item2081262818327984617 (
  cons item2081355721053293497 (
  cons item2082289076473340687 (
  cons item2083910803941982709 (
  cons item2084418176870437571 (
  cons item2086012460156003023 (
  cons item2086463055590246657 (
  cons item2087012347266014921 (nil))))))))))))))))))))))))
end Sieve.Check15b126
