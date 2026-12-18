import Basic
namespace Sieve.Rem7b14
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr10326163 : Nat.Prime 10326163 := 
  lucas 2 [2, 3, 7, 7, 11, 31, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr11, pr31, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr4784107 : Nat.Prime 4784107 := 
  lucas 2 [2, 3, 17, 17, 31, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr31, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr688911409 : Nat.Prime 688911409 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 4784107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr4784107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42682869011362003 : PrimeCert.Good 11 42682869011362003 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 10326163, 688911409] ⟨pr2, pr3, pr10326163, pr688911409, trivial⟩ (by decide +kernel)⟩
theorem pr5273 : Nat.Prime 5273 := by norm_num
theorem pr5557 : Nat.Prime 5557 := by norm_num
theorem pr8563 : Nat.Prime 8563 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr56783 : Nat.Prime 56783 := 
  lucas 5 [2, 11, 29, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42742872046681711 : PrimeCert.Good 11 42742872046681711 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5273, 5557, 8563, 56783] ⟨pr3, pr5273, pr5557, pr8563, pr56783, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr632101 : Nat.Prime 632101 := 
  lucas 2 [2, 2, 3, 5, 5, 7, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr7, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7433 : Nat.Prime 7433 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr11278165231 : Nat.Prime 11278165231 := 
  lucas 3 [2, 3, 3, 5, 23, 733, 7433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr23, pr733, pr7433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42773637124081987 : PrimeCert.Good 11 42773637124081987 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 632101, 11278165231] ⟨pr2, pr3, pr632101, pr11278165231, trivial⟩ (by decide +kernel)⟩
theorem item42775898218132003 : PrimeCert.Good 11 42775898218132003 :=
  composite 3299 (by decide +kernel)
theorem item42814090590061039 : PrimeCert.Good 11 42814090590061039 :=
  composite 19 (by decide +kernel)
theorem item42818268390413839 : PrimeCert.Good 11 42818268390413839 :=
  composite 83 (by decide +kernel)
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr8829757 : Nat.Prime 8829757 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 19, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr19, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22657156463 : Nat.Prime 22657156463 := 
  lucas 5 [2, 1283, 8829757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1283, pr8829757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr714652029155947 : Nat.Prime 714652029155947 := 
  lucas 2 [2, 3, 7, 751, 22657156463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr751, pr22657156463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2858608116623789 : Nat.Prime 2858608116623789 := 
  lucas 2 [2, 2, 714652029155947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr714652029155947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42879121749356839 : PrimeCert.Good 11 42879121749356839 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 2858608116623789] ⟨pr3, pr5, pr2858608116623789, trivial⟩ (by decide +kernel)⟩
theorem item42976798028257003 : PrimeCert.Good 11 42976798028257003 :=
  composite 71 (by decide +kernel)
theorem item43001004510456127 : PrimeCert.Good 11 43001004510456127 :=
  composite 353 (by decide +kernel)
theorem item43010268717035923 : PrimeCert.Good 11 43010268717035923 :=
  composite 359 (by decide +kernel)
theorem item43046241734694139 : PrimeCert.Good 11 43046241734694139 :=
  composite 7759 (by decide +kernel)
theorem item43131508433149039 : PrimeCert.Good 11 43131508433149039 :=
  composite 1297 (by decide +kernel)
theorem item43138348748287027 : PrimeCert.Good 11 43138348748287027 :=
  composite 31 (by decide +kernel)
theorem item43193266775994931 : PrimeCert.Good 11 43193266775994931 :=
  composite 379 (by decide +kernel)
theorem item43249640908824403 : PrimeCert.Good 11 43249640908824403 :=
  composite 131 (by decide +kernel)
theorem item43284398368981183 : PrimeCert.Good 11 43284398368981183 :=
  composite 37 (by decide +kernel)
theorem item43423326267140383 : PrimeCert.Good 11 43423326267140383 :=
  composite 1035730669 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr16631081 : Nat.Prime 16631081 := 
  lucas 7 [2, 2, 2, 5, 19, 79, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr19, pr79, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr332621621 : Nat.Prime 332621621 := 
  lucas 2 [2, 2, 5, 16631081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr16631081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1995729727 : Nat.Prime 1995729727 := 
  lucas 3 [2, 3, 332621621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr332621621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2068609785170587 : Nat.Prime 2068609785170587 := 
  lucas 2 [2, 3, 7, 23, 29, 37, 1995729727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr29, pr37, pr1995729727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43440805488582583 : PrimeCert.Good 11 43440805488582583 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 2068609785170587] ⟨pr3, pr7, pr2068609785170587, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr4973989 : Nat.Prime 4973989 := 
  lucas 6 [2, 2, 3, 457, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr457, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr528207787867 : Nat.Prime 528207787867 := 
  lucas 2 [2, 3, 11, 1609, 4973989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1609, pr4973989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43487875382877979 : PrimeCert.Good 11 43487875382877979 :=
  fun _ => ⟨1, by decide, by decide, success [17, 29, 167, 528207787867] ⟨pr17, pr29, pr167, pr528207787867, trivial⟩ (by decide +kernel)⟩
theorem item43635387934628179 : PrimeCert.Good 11 43635387934628179 :=
  composite 113 (by decide +kernel)
theorem item43692559575050527 : PrimeCert.Good 11 43692559575050527 :=
  composite 263 (by decide +kernel)
theorem item43714381730441839 : PrimeCert.Good 11 43714381730441839 :=
  composite 1031 (by decide +kernel)
theorem item43714647042360379 : PrimeCert.Good 11 43714647042360379 :=
  composite 131 (by decide +kernel)
theorem item43722004276831687 : PrimeCert.Good 11 43722004276831687 :=
  composite 17 (by decide +kernel)
theorem item43733131996098283 : PrimeCert.Good 11 43733131996098283 :=
  composite 1283 (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2398223 : Nat.Prime 2398223 := 
  lucas 5 [2, 31, 47, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr47, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28778677 : Nat.Prime 28778677 := 
  lucas 2 [2, 2, 3, 2398223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2398223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr81847 : Nat.Prime 81847 := 
  lucas 3 [2, 3, 3, 4547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1520226179 : Nat.Prime 1520226179 := 
  lucas 2 [2, 37, 251, 81847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr251, pr81847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43750098172387231 : PrimeCert.Good 11 43750098172387231 :=
  fun _ => ⟨11, by decide, by decide, success [28778677, 1520226179] ⟨pr28778677, pr1520226179, trivial⟩ (by decide +kernel)⟩
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr51971 : Nat.Prime 51971 := 
  lucas 2 [2, 5, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr153997 : Nat.Prime 153997 := 
  lucas 2 [2, 2, 3, 41, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr76613507501 : Nat.Prime 76613507501 := 
  lucas 2 [2, 2, 5, 5, 5, 5, 199, 153997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr5, pr199, pr153997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43798486581679183 : PrimeCert.Good 11 43798486581679183 :=
  fun _ => ⟨1, by decide, by decide, success [11, 51971, 76613507501] ⟨pr11, pr51971, pr76613507501, trivial⟩ (by decide +kernel)⟩
theorem item43811279925304183 : PrimeCert.Good 11 43811279925304183 :=
  composite 23 (by decide +kernel)
theorem pr3253 : Nat.Prime 3253 := by norm_num
theorem pr247229 : Nat.Prime 247229 := 
  lucas 2 [2, 2, 19, 3253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr3253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2966749 : Nat.Prime 2966749 := 
  lucas 6 [2, 2, 3, 247229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr247229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr13697 : Nat.Prime 13697 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr4922701801 : Nat.Prime 4922701801 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 599, 13697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr599, pr13697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43813261936244851 : PrimeCert.Good 11 43813261936244851 :=
  fun _ => ⟨2, by decide, by decide, success [3, 2966749, 4922701801] ⟨pr3, pr2966749, pr4922701801, trivial⟩ (by decide +kernel)⟩
theorem item43832233430622403 : PrimeCert.Good 11 43832233430622403 :=
  composite 13 (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr34361 : Nat.Prime 34361 := 
  lucas 3 [2, 2, 2, 5, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr7187 : Nat.Prime 7187 := by norm_num
theorem pr1276270751647 : Nat.Prime 1276270751647 := 
  lucas 3 [2, 3, 3, 3, 11, 193, 1549, 7187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr193, pr1549, pr7187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43853939297343079 : PrimeCert.Good 11 43853939297343079 :=
  fun _ => ⟨9, by decide, by decide, success [34361, 1276270751647] ⟨pr34361, pr1276270751647, trivial⟩ (by decide +kernel)⟩
theorem pr9133 : Nat.Prime 9133 := by norm_num
theorem pr91331 : Nat.Prime 91331 := 
  lucas 2 [2, 5, 9133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr9133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1643959 : Nat.Prime 1643959 := 
  lucas 3 [2, 3, 3, 91331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr91331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1483429477 : Nat.Prime 1483429477 := 
  lucas 6 [2, 2, 3, 61, 761, 2663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr61, pr761, pr2663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8900576863 : Nat.Prime 8900576863 := 
  lucas 3 [2, 3, 1483429477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1483429477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item43896550317362107 : PrimeCert.Good 11 43896550317362107 :=
  fun _ => ⟨8, by decide, by decide, success [3, 1643959, 8900576863] ⟨pr3, pr1643959, pr8900576863, trivial⟩ (by decide +kernel)⟩
theorem item43901163100755403 : PrimeCert.Good 11 43901163100755403 :=
  composite 40424177 (by decide +kernel)
theorem item43915227290242387 : PrimeCert.Good 11 43915227290242387 :=
  composite 89 (by decide +kernel)
theorem item43981596037071151 : PrimeCert.Good 11 43981596037071151 :=
  composite 41 (by decide +kernel)
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr23687 : Nat.Prime 23687 := 
  lucas 5 [2, 13, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2700319 : Nat.Prime 2700319 := 
  lucas 3 [2, 3, 19, 23687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46441 : Nat.Prime 46441 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3260158201 : Nat.Prime 3260158201 := 
  lucas 14 [2, 2, 2, 3, 3, 3, 5, 5, 13, 46441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr5, pr13, pr46441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item44017335665830627 : PrimeCert.Good 11 44017335665830627 :=
  fun _ => ⟨5, by decide, by decide, success [5, 2700319, 3260158201] ⟨pr5, pr2700319, pr3260158201, trivial⟩ (by decide +kernel)⟩
theorem item44034277344377587 : PrimeCert.Good 11 44034277344377587 :=
  composite 1063 (by decide +kernel)
theorem item44038530668121739 : PrimeCert.Good 11 44038530668121739 :=
  composite 163 (by decide +kernel)
theorem item44165213539445527 : PrimeCert.Good 11 44165213539445527 :=
  composite 223 (by decide +kernel)
theorem item44181868632435727 : PrimeCert.Good 11 44181868632435727 :=
  composite 43 (by decide +kernel)
theorem item44207837778624307 : PrimeCert.Good 11 44207837778624307 :=
  composite 269 (by decide +kernel)
theorem item44322420259546927 : PrimeCert.Good 11 44322420259546927 :=
  composite 5653 (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr20297 : Nat.Prime 20297 := 
  lucas 3 [2, 2, 2, 43, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8059 : Nat.Prime 8059 := by norm_num
theorem pr145063 : Nat.Prime 145063 := 
  lucas 3 [2, 3, 3, 8059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr8059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397762747 : Nat.Prime 397762747 := 
  lucas 2 [2, 3, 457, 145063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr457, pr145063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item44347133883893551 : PrimeCert.Good 11 44347133883893551 :=
  fun _ => ⟨6, by decide, by decide, success [3, 1831, 20297, 397762747] ⟨pr3, pr1831, pr20297, pr397762747, trivial⟩ (by decide +kernel)⟩
theorem item44371714577842087 : PrimeCert.Good 11 44371714577842087 :=
  composite 571 (by decide +kernel)
theorem item44430829602211483 : PrimeCert.Good 11 44430829602211483 :=
  composite 541 (by decide +kernel)
theorem item44454507940780387 : PrimeCert.Good 11 44454507940780387 :=
  composite 38693 (by decide +kernel)
theorem item44575862467037227 : PrimeCert.Good 11 44575862467037227 :=
  composite 163 (by decide +kernel)
theorem item44608944976120627 : PrimeCert.Good 11 44608944976120627 :=
  composite 10151 (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr189961 : Nat.Prime 189961 := 
  lucas 13 [2, 2, 2, 3, 5, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr469583593 : Nat.Prime 469583593 := 
  lucas 5 [2, 2, 2, 3, 103, 189961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr103, pr189961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item44630638594918531 : PrimeCert.Good 11 44630638594918531 :=
  fun _ => ⟨3, by decide, by decide, success [7, 89, 373, 409, 469583593] ⟨pr7, pr89, pr373, pr409, pr469583593, trivial⟩ (by decide +kernel)⟩
theorem item44714240109794923 : PrimeCert.Good 11 44714240109794923 :=
  composite 97 (by decide +kernel)
theorem item44735345094150187 : PrimeCert.Good 11 44735345094150187 :=
  composite 68311 (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr103801 : Nat.Prime 103801 := 
  lucas 14 [2, 2, 2, 3, 5, 5, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42143207 : Nat.Prime 42143207 := 
  lucas 5 [2, 7, 29, 103801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr103801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40591 : Nat.Prime 40591 := 
  lucas 13 [2, 3, 3, 5, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487093 : Nat.Prime 487093 := 
  lucas 2 [2, 2, 3, 40591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr40591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14944137300638729 : Nat.Prime 14944137300638729 := 
  lucas 3 [2, 2, 2, 7, 13, 487093, 42143207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr487093, pr42143207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item44832411901916251 : PrimeCert.Good 11 44832411901916251 :=
  fun _ => ⟨6, by decide, by decide, success [3, 14944137300638729] ⟨pr3, pr14944137300638729, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr4219 : Nat.Prime 4219 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr5518453 : Nat.Prime 5518453 := 
  lucas 5 [2, 2, 3, 109, 4219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr109, pr4219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr452513147 : Nat.Prime 452513147 := 
  lucas 2 [2, 41, 5518453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr5518453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item44855970706454587 : PrimeCert.Good 11 44855970706454587 :=
  fun _ => ⟨11, by decide, by decide, success [17, 47, 97, 1279, 452513147] ⟨pr17, pr47, pr97, pr1279, pr452513147, trivial⟩ (by decide +kernel)⟩
theorem item44870435521496323 : PrimeCert.Good 11 44870435521496323 :=
  composite 79 (by decide +kernel)
def entries : List ℕ := [42682869011362003, 42742872046681711, 42773637124081987, 42775898218132003, 42814090590061039, 42818268390413839, 42879121749356839, 42976798028257003, 43001004510456127, 43010268717035923, 43046241734694139, 43131508433149039, 43138348748287027, 43193266775994931, 43249640908824403, 43284398368981183, 43423326267140383, 43440805488582583, 43487875382877979, 43635387934628179, 43692559575050527, 43714381730441839, 43714647042360379, 43722004276831687, 43733131996098283, 43750098172387231, 43798486581679183, 43811279925304183, 43813261936244851, 43832233430622403, 43853939297343079, 43896550317362107, 43901163100755403, 43915227290242387, 43981596037071151, 44017335665830627, 44034277344377587, 44038530668121739, 44165213539445527, 44181868632435727, 44207837778624307, 44322420259546927, 44347133883893551, 44371714577842087, 44430829602211483, 44454507940780387, 44575862467037227, 44608944976120627, 44630638594918531, 44714240109794923, 44735345094150187, 44832411901916251, 44855970706454587, 44870435521496323]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item42682869011362003 (
  cons item42742872046681711 (
  cons item42773637124081987 (
  cons item42775898218132003 (
  cons item42814090590061039 (
  cons item42818268390413839 (
  cons item42879121749356839 (
  cons item42976798028257003 (
  cons item43001004510456127 (
  cons item43010268717035923 (
  cons item43046241734694139 (
  cons item43131508433149039 (
  cons item43138348748287027 (
  cons item43193266775994931 (
  cons item43249640908824403 (
  cons item43284398368981183 (
  cons item43423326267140383 (
  cons item43440805488582583 (
  cons item43487875382877979 (
  cons item43635387934628179 (
  cons item43692559575050527 (
  cons item43714381730441839 (
  cons item43714647042360379 (
  cons item43722004276831687 (
  cons item43733131996098283 (
  cons item43750098172387231 (
  cons item43798486581679183 (
  cons item43811279925304183 (
  cons item43813261936244851 (
  cons item43832233430622403 (
  cons item43853939297343079 (
  cons item43896550317362107 (
  cons item43901163100755403 (
  cons item43915227290242387 (
  cons item43981596037071151 (
  cons item44017335665830627 (
  cons item44034277344377587 (
  cons item44038530668121739 (
  cons item44165213539445527 (
  cons item44181868632435727 (
  cons item44207837778624307 (
  cons item44322420259546927 (
  cons item44347133883893551 (
  cons item44371714577842087 (
  cons item44430829602211483 (
  cons item44454507940780387 (
  cons item44575862467037227 (
  cons item44608944976120627 (
  cons item44630638594918531 (
  cons item44714240109794923 (
  cons item44735345094150187 (
  cons item44832411901916251 (
  cons item44855970706454587 (
  cons item44870435521496323 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b14
