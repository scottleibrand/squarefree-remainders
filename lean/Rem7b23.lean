import Basic
namespace Sieve.Rem7b23
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr180847 : Nat.Prime 180847 := 
  lucas 6 [2, 3, 3, 3, 17, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1046179 : Nat.Prime 1046179 := 
  lucas 2 [2, 3, 3, 7, 19, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr19, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr65457327673 : Nat.Prime 65457327673 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 79, 1046179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr79, pr1046179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71026568026074187 : PrimeCert.Good 11 71026568026074187 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 180847, 65457327673] ⟨pr2, pr3, pr180847, pr65457327673, trivial⟩ (by decide +kernel)⟩
theorem item71045209390413679 : PrimeCert.Good 11 71045209390413679 :=
  composite 73 (by decide +kernel)
theorem item71153880912908179 : PrimeCert.Good 11 71153880912908179 :=
  composite 367 (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr40507 : Nat.Prime 40507 := 
  lucas 2 [2, 3, 43, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr17276177 : Nat.Prime 17276177 := 
  lucas 3 [2, 2, 2, 2, 31, 61, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr61, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71162582679737683 : PrimeCert.Good 11 71162582679737683 :=
  fun _ => ⟨9, by decide, by decide, success [7, 73, 199, 40507, 17276177] ⟨pr7, pr73, pr199, pr40507, pr17276177, trivial⟩ (by decide +kernel)⟩
theorem item71210393992128679 : PrimeCert.Good 11 71210393992128679 :=
  composite 9239 (by decide +kernel)
theorem item71218727915843923 : PrimeCert.Good 11 71218727915843923 :=
  composite 31 (by decide +kernel)
theorem item71237721907022227 : PrimeCert.Good 11 71237721907022227 :=
  composite 29 (by decide +kernel)
theorem item71244468948660379 : PrimeCert.Good 11 71244468948660379 :=
  composite 5189 (by decide +kernel)
theorem item71266419358839979 : PrimeCert.Good 11 71266419358839979 :=
  composite 20369 (by decide +kernel)
theorem item71280520715456431 : PrimeCert.Good 11 71280520715456431 :=
  composite 7457 (by decide +kernel)
theorem item71288833311751651 : PrimeCert.Good 11 71288833311751651 :=
  composite 607 (by decide +kernel)
theorem item71491799003328439 : PrimeCert.Good 11 71491799003328439 :=
  composite 241 (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr131249 : Nat.Prime 131249 := 
  lucas 3 [2, 2, 2, 2, 13, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr1122481 : Nat.Prime 1122481 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67348861 : Nat.Prime 67348861 := 
  lucas 2 [2, 2, 3, 5, 1122481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1122481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr544717587769 : Nat.Prime 544717587769 := 
  lucas 7 [2, 2, 2, 3, 337, 67348861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr337, pr67348861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71493638677093483 : PrimeCert.Good 11 71493638677093483 :=
  fun _ => ⟨1, by decide, by decide, success [131249, 544717587769] ⟨pr131249, pr544717587769, trivial⟩ (by decide +kernel)⟩
theorem item71495904422097583 : PrimeCert.Good 11 71495904422097583 :=
  composite 569 (by decide +kernel)
theorem item71502203601185407 : PrimeCert.Good 11 71502203601185407 :=
  composite 29 (by decide +kernel)
theorem item71549980975343203 : PrimeCert.Good 11 71549980975343203 :=
  composite 97 (by decide +kernel)
theorem item71599396595105887 : PrimeCert.Good 11 71599396595105887 :=
  composite 1567 (by decide +kernel)
theorem item71663935750234027 : PrimeCert.Good 11 71663935750234027 :=
  composite 271 (by decide +kernel)
theorem item71669843715079303 : PrimeCert.Good 11 71669843715079303 :=
  composite 31 (by decide +kernel)
theorem item71707947271672723 : PrimeCert.Good 11 71707947271672723 :=
  composite 11 (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr11383 : Nat.Prime 11383 := 
  lucas 5 [2, 3, 7, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273193 : Nat.Prime 273193 := 
  lucas 13 [2, 2, 2, 3, 11383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr38793407 : Nat.Prime 38793407 := 
  lucas 5 [2, 71, 273193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr273193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36853736651 : Nat.Prime 36853736651 := 
  lucas 6 [2, 5, 5, 19, 38793407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr19, pr38793407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr34759 : Nat.Prime 34759 := 
  lucas 6 [2, 3, 3, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10247992258016873 : Nat.Prime 10247992258016873 := 
  lucas 3 [2, 2, 2, 34759, 36853736651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr34759, pr36853736651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71735945806118239 : PrimeCert.Good 11 71735945806118239 :=
  fun _ => ⟨7, by decide, by decide, success [7, 10247992258016873] ⟨pr7, pr10247992258016873, trivial⟩ (by decide +kernel)⟩
theorem item71797555755991951 : PrimeCert.Good 11 71797555755991951 :=
  composite 43 (by decide +kernel)
theorem item71813927221029403 : PrimeCert.Good 11 71813927221029403 :=
  composite 1627 (by decide +kernel)
theorem item71846994945134707 : PrimeCert.Good 11 71846994945134707 :=
  composite 534659 (by decide +kernel)
theorem item71920856535659503 : PrimeCert.Good 11 71920856535659503 :=
  composite 53 (by decide +kernel)
theorem item71960892330530851 : PrimeCert.Good 11 71960892330530851 :=
  composite 17903 (by decide +kernel)
theorem item71973909119321395 : PrimeCert.Good 11 71973909119321395 :=
  composite 5 (by decide +kernel)
theorem item71990890189018459 : PrimeCert.Good 11 71990890189018459 :=
  composite 9887 (by decide +kernel)
theorem item72025417247379451 : PrimeCert.Good 11 72025417247379451 :=
  composite 37 (by decide +kernel)
theorem item72090387973816279 : PrimeCert.Good 11 72090387973816279 :=
  composite 11477237 (by decide +kernel)
theorem item72107152888032907 : PrimeCert.Good 11 72107152888032907 :=
  composite 59 (by decide +kernel)
theorem item72159802381359331 : PrimeCert.Good 11 72159802381359331 :=
  composite 7152643 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1605941 : Nat.Prime 1605941 := 
  lucas 2 [2, 2, 5, 7, 11471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr16301 : Nat.Prime 16301 := 
  lucas 2 [2, 2, 5, 5, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130409 : Nat.Prime 130409 := 
  lucas 3 [2, 2, 2, 16301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr16301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr14980342649 : Nat.Prime 14980342649 := 
  lucas 3 [2, 2, 2, 83, 173, 130409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83, pr173, pr130409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72172639362233383 : PrimeCert.Good 11 72172639362233383 :=
  fun _ => ⟨8, by decide, by decide, success [3, 1605941, 14980342649] ⟨pr3, pr1605941, pr14980342649, trivial⟩ (by decide +kernel)⟩
theorem item72175840414491607 : PrimeCert.Good 11 72175840414491607 :=
  composite 401 (by decide +kernel)
theorem item72205054441761427 : PrimeCert.Good 11 72205054441761427 :=
  composite 59 (by decide +kernel)
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr26263 : Nat.Prime 26263 := 
  lucas 3 [2, 3, 3, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26297 : Nat.Prime 26297 := 
  lucas 3 [2, 2, 2, 19, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8167 : Nat.Prime 8167 := by norm_num
theorem pr104619271 : Nat.Prime 104619271 := 
  lucas 11 [2, 3, 5, 7, 61, 8167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr61, pr8167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72254055697637083 : PrimeCert.Good 11 72254055697637083 :=
  fun _ => ⟨1, by decide, by decide, success [26263, 26297, 104619271] ⟨pr26263, pr26297, pr104619271, trivial⟩ (by decide +kernel)⟩
theorem item72306028478898223 : PrimeCert.Good 11 72306028478898223 :=
  composite 197 (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr21521 : Nat.Prime 21521 := 
  lucas 3 [2, 2, 2, 2, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr258253 : Nat.Prime 258253 := 
  lucas 2 [2, 2, 3, 21521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr21521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr34105031 : Nat.Prime 34105031 := 
  lucas 7 [2, 5, 41, 193, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr193, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140035257287 : Nat.Prime 140035257287 := 
  lucas 5 [2, 2053, 34105031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2053, pr34105031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72329050600279223 : Nat.Prime 72329050600279223 := 
  lucas 5 [2, 258253, 140035257287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr258253, pr140035257287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72329050600279351 : PrimeCert.Good 11 72329050600279351 :=
  fun _ => ⟨7, by decide, by decide, success [72329050600279223] ⟨pr72329050600279223, trivial⟩ (by decide +kernel)⟩
theorem item72428328249269407 : PrimeCert.Good 11 72428328249269407 :=
  composite 569 (by decide +kernel)
theorem item72431839291566751 : PrimeCert.Good 11 72431839291566751 :=
  composite 83 (by decide +kernel)
theorem item72502678869331327 : PrimeCert.Good 11 72502678869331327 :=
  composite 79 (by decide +kernel)
theorem item72560932802919079 : PrimeCert.Good 11 72560932802919079 :=
  composite 263 (by decide +kernel)
theorem item72596885553200131 : PrimeCert.Good 11 72596885553200131 :=
  composite 747239 (by decide +kernel)
theorem item72608357699651131 : PrimeCert.Good 11 72608357699651131 :=
  composite 108343427 (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr43261 : Nat.Prime 43261 := 
  lucas 2 [2, 2, 3, 5, 7, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1990007 : Nat.Prime 1990007 := 
  lucas 5 [2, 23, 43261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr43261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2077567309 : Nat.Prime 2077567309 := 
  lucas 2 [2, 2, 3, 3, 29, 1990007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr1990007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72714637670432587 : PrimeCert.Good 11 72714637670432587 :=
  fun _ => ⟨5, by decide, by decide, success [5, 7, 757, 1321, 2077567309] ⟨pr5, pr7, pr757, pr1321, pr2077567309, trivial⟩ (by decide +kernel)⟩
theorem item72750496373110483 : PrimeCert.Good 11 72750496373110483 :=
  composite 29 (by decide +kernel)
theorem item72766506194665639 : PrimeCert.Good 11 72766506194665639 :=
  composite 53 (by decide +kernel)
theorem item72818887914726451 : PrimeCert.Good 11 72818887914726451 :=
  composite 89 (by decide +kernel)
theorem item72832310565523027 : PrimeCert.Good 11 72832310565523027 :=
  composite 43 (by decide +kernel)
theorem item72836706000161023 : PrimeCert.Good 11 72836706000161023 :=
  composite 2473 (by decide +kernel)
theorem item72948111968823631 : PrimeCert.Good 11 72948111968823631 :=
  composite 1607 (by decide +kernel)
theorem item72952379862315703 : PrimeCert.Good 11 72952379862315703 :=
  composite 17 (by decide +kernel)
theorem item72967693711532407 : PrimeCert.Good 11 72967693711532407 :=
  composite 5779 (by decide +kernel)
theorem item73022097450055723 : PrimeCert.Good 11 73022097450055723 :=
  composite 67 (by decide +kernel)
theorem item73026111816738187 : PrimeCert.Good 11 73026111816738187 :=
  composite 3947 (by decide +kernel)
theorem item73116252595890583 : PrimeCert.Good 11 73116252595890583 :=
  composite 137 (by decide +kernel)
theorem item73141929520871551 : PrimeCert.Good 11 73141929520871551 :=
  composite 163 (by decide +kernel)
theorem item73209248018323603 : PrimeCert.Good 11 73209248018323603 :=
  composite 43 (by decide +kernel)
theorem item73304722324310551 : PrimeCert.Good 11 73304722324310551 :=
  composite 277 (by decide +kernel)
theorem item73374234826129063 : PrimeCert.Good 11 73374234826129063 :=
  composite 31 (by decide +kernel)
theorem item73437506824063831 : PrimeCert.Good 11 73437506824063831 :=
  composite 3229 (by decide +kernel)
theorem item73456397522355103 : PrimeCert.Good 11 73456397522355103 :=
  composite 647 (by decide +kernel)
theorem item73457455422573331 : PrimeCert.Good 11 73457455422573331 :=
  composite 23967143 (by decide +kernel)
theorem item73556334150520579 : PrimeCert.Good 11 73556334150520579 :=
  composite 225752557 (by decide +kernel)
theorem item73566882632108527 : PrimeCert.Good 11 73566882632108527 :=
  composite 263 (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr319237 : Nat.Prime 319237 := 
  lucas 2 [2, 2, 3, 37, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr39749 : Nat.Prime 39749 := 
  lucas 2 [2, 2, 19, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr556487 : Nat.Prime 556487 := 
  lucas 5 [2, 7, 39749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr39749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4518674441 : Nat.Prime 4518674441 := 
  lucas 3 [2, 2, 2, 5, 7, 29, 556487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr29, pr556487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item73568931698597623 : PrimeCert.Good 11 73568931698597623 :=
  fun _ => ⟨8, by decide, by decide, success [3, 17, 319237, 4518674441] ⟨pr3, pr17, pr319237, pr4518674441, trivial⟩ (by decide +kernel)⟩
theorem item73613076039154303 : PrimeCert.Good 11 73613076039154303 :=
  composite 37 (by decide +kernel)
theorem pr6883 : Nat.Prime 6883 := by norm_num
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr6113111 : Nat.Prime 6113111 := 
  lucas 7 [2, 5, 227, 2693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr227, pr2693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155004042517 : Nat.Prime 155004042517 := 
  lucas 2 [2, 2, 3, 2113, 6113111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2113, pr6113111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item73615604900471323 : PrimeCert.Good 11 73615604900471323 :=
  fun _ => ⟨6, by decide, by decide, success [3, 23, 6883, 155004042517] ⟨pr3, pr23, pr6883, pr155004042517, trivial⟩ (by decide +kernel)⟩
theorem item73629711680792551 : PrimeCert.Good 11 73629711680792551 :=
  composite 241 (by decide +kernel)
theorem item73640515538930839 : PrimeCert.Good 11 73640515538930839 :=
  composite 101 (by decide +kernel)
theorem item73658315678746003 : PrimeCert.Good 11 73658315678746003 :=
  composite 3966773 (by decide +kernel)
theorem item73674099718390987 : PrimeCert.Good 11 73674099718390987 :=
  composite 131 (by decide +kernel)
theorem item73805207824597939 : PrimeCert.Good 11 73805207824597939 :=
  composite 460600897 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr3312031 : Nat.Prime 3312031 := 
  lucas 3 [2, 3, 5, 113, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr113, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr679753 : Nat.Prime 679753 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31268639 : Nat.Prime 31268639 := 
  lucas 17 [2, 23, 679753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr679753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item73943769010807627 : PrimeCert.Good 11 73943769010807627 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 17, 3312031, 31268639] ⟨pr2, pr3, pr7, pr17, pr3312031, pr31268639, trivial⟩ (by decide +kernel)⟩
theorem item74014092917570779 : PrimeCert.Good 11 74014092917570779 :=
  composite 36559 (by decide +kernel)
theorem item74027845855732651 : PrimeCert.Good 11 74027845855732651 :=
  composite 67 (by decide +kernel)
theorem item74088222840321127 : PrimeCert.Good 11 74088222840321127 :=
  composite 883 (by decide +kernel)
theorem item74222033812002007 : PrimeCert.Good 11 74222033812002007 :=
  composite 193789 (by decide +kernel)
theorem item74232631814468551 : PrimeCert.Good 11 74232631814468551 :=
  composite 73 (by decide +kernel)
theorem item74333590474627087 : PrimeCert.Good 11 74333590474627087 :=
  composite 89 (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr2599859 : Nat.Prime 2599859 := 
  lucas 2 [2, 251, 5179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr251, pr5179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr6588042707 : Nat.Prime 6588042707 := 
  lucas 2 [2, 7, 181, 2599859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr181, pr2599859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item74335554020377339 : PrimeCert.Good 11 74335554020377339 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 7, 41, 2621, 6588042707] ⟨pr3, pr5, pr7, pr41, pr2621, pr6588042707, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [71026568026074187, 71045209390413679, 71153880912908179, 71162582679737683, 71210393992128679, 71218727915843923, 71237721907022227, 71244468948660379, 71266419358839979, 71280520715456431, 71288833311751651, 71491799003328439, 71493638677093483, 71495904422097583, 71502203601185407, 71549980975343203, 71599396595105887, 71663935750234027, 71669843715079303, 71707947271672723, 71735945806118239, 71797555755991951, 71813927221029403, 71846994945134707, 71920856535659503, 71960892330530851, 71973909119321395, 71990890189018459, 72025417247379451, 72090387973816279, 72107152888032907, 72159802381359331, 72172639362233383, 72175840414491607, 72205054441761427, 72254055697637083, 72306028478898223, 72329050600279351, 72428328249269407, 72431839291566751, 72502678869331327, 72560932802919079, 72596885553200131, 72608357699651131, 72714637670432587, 72750496373110483, 72766506194665639, 72818887914726451, 72832310565523027, 72836706000161023, 72948111968823631, 72952379862315703, 72967693711532407, 73022097450055723, 73026111816738187, 73116252595890583, 73141929520871551, 73209248018323603, 73304722324310551, 73374234826129063, 73437506824063831, 73456397522355103, 73457455422573331, 73556334150520579, 73566882632108527, 73568931698597623, 73613076039154303, 73615604900471323, 73629711680792551, 73640515538930839, 73658315678746003, 73674099718390987, 73805207824597939, 73943769010807627, 74014092917570779, 74027845855732651, 74088222840321127, 74222033812002007, 74232631814468551, 74333590474627087, 74335554020377339]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item71026568026074187 (
  cons item71045209390413679 (
  cons item71153880912908179 (
  cons item71162582679737683 (
  cons item71210393992128679 (
  cons item71218727915843923 (
  cons item71237721907022227 (
  cons item71244468948660379 (
  cons item71266419358839979 (
  cons item71280520715456431 (
  cons item71288833311751651 (
  cons item71491799003328439 (
  cons item71493638677093483 (
  cons item71495904422097583 (
  cons item71502203601185407 (
  cons item71549980975343203 (
  cons item71599396595105887 (
  cons item71663935750234027 (
  cons item71669843715079303 (
  cons item71707947271672723 (
  cons item71735945806118239 (
  cons item71797555755991951 (
  cons item71813927221029403 (
  cons item71846994945134707 (
  cons item71920856535659503 (
  cons item71960892330530851 (
  cons item71973909119321395 (
  cons item71990890189018459 (
  cons item72025417247379451 (
  cons item72090387973816279 (
  cons item72107152888032907 (
  cons item72159802381359331 (
  cons item72172639362233383 (
  cons item72175840414491607 (
  cons item72205054441761427 (
  cons item72254055697637083 (
  cons item72306028478898223 (
  cons item72329050600279351 (
  cons item72428328249269407 (
  cons item72431839291566751 (
  cons item72502678869331327 (
  cons item72560932802919079 (
  cons item72596885553200131 (
  cons item72608357699651131 (
  cons item72714637670432587 (
  cons item72750496373110483 (
  cons item72766506194665639 (
  cons item72818887914726451 (
  cons item72832310565523027 (
  cons item72836706000161023 (
  cons item72948111968823631 (
  cons item72952379862315703 (
  cons item72967693711532407 (
  cons item73022097450055723 (
  cons item73026111816738187 (
  cons item73116252595890583 (
  cons item73141929520871551 (
  cons item73209248018323603 (
  cons item73304722324310551 (
  cons item73374234826129063 (
  cons item73437506824063831 (
  cons item73456397522355103 (
  cons item73457455422573331 (
  cons item73556334150520579 (
  cons item73566882632108527 (
  cons item73568931698597623 (
  cons item73613076039154303 (
  cons item73615604900471323 (
  cons item73629711680792551 (
  cons item73640515538930839 (
  cons item73658315678746003 (
  cons item73674099718390987 (
  cons item73805207824597939 (
  cons item73943769010807627 (
  cons item74014092917570779 (
  cons item74027845855732651 (
  cons item74088222840321127 (
  cons item74222033812002007 (
  cons item74232631814468551 (
  cons item74333590474627087 (
  cons item74335554020377339 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b23
