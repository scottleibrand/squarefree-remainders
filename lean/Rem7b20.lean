import Basic
namespace Sieve.Rem7b20
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item62584503998480251 : PrimeCert.Good 11 62584503998480251 :=
  composite 179 (by decide +kernel)
theorem item62587999543052887 : PrimeCert.Good 11 62587999543052887 :=
  composite 108961 (by decide +kernel)
theorem item62588366460591451 : PrimeCert.Good 11 62588366460591451 :=
  composite 107 (by decide +kernel)
theorem item62590072029793387 : PrimeCert.Good 11 62590072029793387 :=
  composite 3782293 (by decide +kernel)
theorem item62625117230104003 : PrimeCert.Good 11 62625117230104003 :=
  composite 59 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr11831 : Nat.Prime 11831 := 
  lucas 7 [2, 5, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3691273 : Nat.Prime 3691273 := 
  lucas 7 [2, 2, 2, 3, 13, 11831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr11831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr930200797 : Nat.Prime 930200797 := 
  lucas 6 [2, 2, 3, 3, 7, 3691273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr3691273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5171 : Nat.Prime 5171 := by norm_num
theorem pr10343 : Nat.Prime 10343 := 
  lucas 5 [2, 5171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57726401060227 : Nat.Prime 57726401060227 := 
  lucas 7 [2, 3, 10343, 930200797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10343, pr930200797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62633145150346327 : PrimeCert.Good 11 62633145150346327 :=
  fun _ => ⟨5, by decide, by decide, success [5, 7, 31, 57726401060227] ⟨pr5, pr7, pr31, pr57726401060227, trivial⟩ (by decide +kernel)⟩
theorem item62701941260212531 : PrimeCert.Good 11 62701941260212531 :=
  composite 2388539 (by decide +kernel)
theorem item62708600737286827 : PrimeCert.Good 11 62708600737286827 :=
  composite 29 (by decide +kernel)
theorem item62728239579790579 : PrimeCert.Good 11 62728239579790579 :=
  composite 19305569 (by decide +kernel)
theorem item62744700532865551 : PrimeCert.Good 11 62744700532865551 :=
  composite 142501 (by decide +kernel)
theorem item62836540816732531 : PrimeCert.Good 11 62836540816732531 :=
  composite 421 (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr15619 : Nat.Prime 15619 := 
  lucas 7 [2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr17333 : Nat.Prime 17333 := 
  lucas 2 [2, 2, 7, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623989 : Nat.Prime 623989 := 
  lucas 2 [2, 2, 3, 3, 17333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr2328726949 : Nat.Prime 2328726949 := 
  lucas 2 [2, 2, 3, 311, 623989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr311, pr623989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20950494460664257 : Nat.Prime 20950494460664257 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 15619, 2328726949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr15619, pr2328726949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62851483381993027 : PrimeCert.Good 11 62851483381993027 :=
  fun _ => ⟨8, by decide, by decide, success [3, 20950494460664257] ⟨pr3, pr20950494460664257, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr625409 : Nat.Prime 625409 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 2, 7, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50032721 : Nat.Prime 50032721 := 
  lucas 3 [2, 2, 2, 2, 5, 625409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr625409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr202132192841 : Nat.Prime 202132192841 := 
  lucas 3 [2, 2, 2, 5, 101, 50032721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr101, pr50032721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr20976470444267617 : Nat.Prime 20976470444267617 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 23, 47, 202132192841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr23, pr47, pr202132192841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62929411332803107 : PrimeCert.Good 11 62929411332803107 :=
  fun _ => ⟨8, by decide, by decide, success [3, 20976470444267617] ⟨pr3, pr20976470444267617, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2879 : Nat.Prime 2879 := by norm_num
theorem pr49628203 : Nat.Prime 49628203 := 
  lucas 2 [2, 3, 13, 13, 17, 2879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr17, pr2879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1091820467 : Nat.Prime 1091820467 := 
  lucas 2 [2, 11, 49628203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr49628203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366851676913 : Nat.Prime 366851676913 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 1091820467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr1091820467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14674067076521 : Nat.Prime 14674067076521 := 
  lucas 6 [2, 2, 2, 5, 366851676913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr366851676913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item62966421825351739 : PrimeCert.Good 11 62966421825351739 :=
  fun _ => ⟨7, by decide, by decide, success [7, 613, 14674067076521] ⟨pr7, pr613, pr14674067076521, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr433571 : Nat.Prime 433571 := 
  lucas 2 [2, 5, 191, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr191, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr12781 : Nat.Prime 12781 := 
  lucas 2 [2, 2, 3, 3, 5, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr230059 : Nat.Prime 230059 := 
  lucas 2 [2, 3, 3, 12781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr12781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13159 : Nat.Prime 13159 := 
  lucas 3 [2, 3, 3, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145312626289 : Nat.Prime 145312626289 := 
  lucas 11 [2, 2, 2, 2, 3, 13159, 230059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13159, pr230059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63003340692748051 : PrimeCert.Good 11 63003340692748051 :=
  fun _ => ⟨5, by decide, by decide, success [433571, 145312626289] ⟨pr433571, pr145312626289, trivial⟩ (by decide +kernel)⟩
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr5639 : Nat.Prime 5639 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr12821032321313 : Nat.Prime 12821032321313 := 
  lucas 3 [2, 2, 2, 2, 2, 73, 523, 1861, 5639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr73, pr523, pr1861, pr5639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63015373859253523 : PrimeCert.Good 11 63015373859253523 :=
  fun _ => ⟨7, by decide, by decide, success [5, 983, 12821032321313] ⟨pr5, pr983, pr12821032321313, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr78737 : Nat.Prime 78737 := 
  lucas 3 [2, 2, 2, 2, 7, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr152777 : Nat.Prime 152777 := 
  lucas 3 [2, 2, 2, 13, 13, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr13, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr13859 : Nat.Prime 13859 := 
  lucas 2 [2, 13, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249463 : Nat.Prime 249463 := 
  lucas 3 [2, 3, 3, 13859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63017660588977483 : PrimeCert.Good 11 63017660588977483 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 78737, 152777, 249463] ⟨pr3, pr7, pr78737, pr152777, pr249463, trivial⟩ (by decide +kernel)⟩
theorem item63027803331027439 : PrimeCert.Good 11 63027803331027439 :=
  composite 19 (by decide +kernel)
theorem item63063843264368179 : PrimeCert.Good 11 63063843264368179 :=
  composite 23 (by decide +kernel)
theorem item63111404080941451 : PrimeCert.Good 11 63111404080941451 :=
  composite 53 (by decide +kernel)
theorem item63115037578796407 : PrimeCert.Good 11 63115037578796407 :=
  composite 14100043 (by decide +kernel)
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr17599 : Nat.Prime 17599 := 
  lucas 6 [2, 3, 7, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr83431 : Nat.Prime 83431 := 
  lucas 12 [2, 3, 3, 3, 3, 5, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr734192801 : Nat.Prime 734192801 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 11, 83431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr11, pr83431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63119373726943123 : PrimeCert.Good 11 63119373726943123 :=
  fun _ => ⟨3, by decide, by decide, success [5, 977, 17599, 734192801] ⟨pr5, pr977, pr17599, pr734192801, trivial⟩ (by decide +kernel)⟩
theorem item63132095151430603 : PrimeCert.Good 11 63132095151430603 :=
  composite 929 (by decide +kernel)
theorem item63144066878231623 : PrimeCert.Good 11 63144066878231623 :=
  composite 191 (by decide +kernel)
theorem item63195667711092079 : PrimeCert.Good 11 63195667711092079 :=
  composite 131 (by decide +kernel)
theorem item63218135731607287 : PrimeCert.Good 11 63218135731607287 :=
  composite 181 (by decide +kernel)
theorem item63242638727225623 : PrimeCert.Good 11 63242638727225623 :=
  composite 167 (by decide +kernel)
theorem item63245907631703887 : PrimeCert.Good 11 63245907631703887 :=
  composite 881 (by decide +kernel)
theorem item63275308241709103 : PrimeCert.Good 11 63275308241709103 :=
  composite 402450509 (by decide +kernel)
theorem item63278876899165831 : PrimeCert.Good 11 63278876899165831 :=
  composite 63131 (by decide +kernel)
theorem item63360354040080127 : PrimeCert.Good 11 63360354040080127 :=
  composite 47 (by decide +kernel)
theorem item63420064725414931 : PrimeCert.Good 11 63420064725414931 :=
  composite 21143 (by decide +kernel)
theorem item63445123715255179 : PrimeCert.Good 11 63445123715255179 :=
  composite 3144467 (by decide +kernel)
theorem item63505414039666831 : PrimeCert.Good 11 63505414039666831 :=
  composite 839 (by decide +kernel)
theorem item63513106456211287 : PrimeCert.Good 11 63513106456211287 :=
  composite 59 (by decide +kernel)
theorem pr8839 : Nat.Prime 8839 := by norm_num
theorem pr4596281 : Nat.Prime 4596281 := 
  lucas 3 [2, 2, 2, 5, 13, 8839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr8839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr3581 : Nat.Prime 3581 := by norm_num
theorem pr4612900961 : Nat.Prime 4612900961 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 83, 97, 3581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr83, pr97, pr3581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item63606567125778379 : PrimeCert.Good 11 63606567125778379 :=
  fun _ => ⟨8, by decide, by decide, success [3, 4596281, 4612900961] ⟨pr3, pr4596281, pr4612900961, trivial⟩ (by decide +kernel)⟩
theorem item63619722131357851 : PrimeCert.Good 11 63619722131357851 :=
  composite 157 (by decide +kernel)
theorem item63646813450796083 : PrimeCert.Good 11 63646813450796083 :=
  composite 52673 (by decide +kernel)
theorem item63652303022644123 : PrimeCert.Good 11 63652303022644123 :=
  composite 301216141 (by decide +kernel)
theorem item63672108605479879 : PrimeCert.Good 11 63672108605479879 :=
  composite 1619 (by decide +kernel)
theorem item63844844959198951 : PrimeCert.Good 11 63844844959198951 :=
  composite 101 (by decide +kernel)
theorem item63848065061891023 : PrimeCert.Good 11 63848065061891023 :=
  composite 101 (by decide +kernel)
theorem item63875145897506707 : PrimeCert.Good 11 63875145897506707 :=
  composite 229 (by decide +kernel)
theorem item63899216018714707 : PrimeCert.Good 11 63899216018714707 :=
  composite 17 (by decide +kernel)
theorem item63920941174362031 : PrimeCert.Good 11 63920941174362031 :=
  composite 97 (by decide +kernel)
theorem item64020189603208939 : PrimeCert.Good 11 64020189603208939 :=
  composite 5059 (by decide +kernel)
theorem item64032204745823407 : PrimeCert.Good 11 64032204745823407 :=
  composite 2287 (by decide +kernel)
theorem item64036967539618627 : PrimeCert.Good 11 64036967539618627 :=
  composite 67 (by decide +kernel)
theorem item64112648158168387 : PrimeCert.Good 11 64112648158168387 :=
  composite 31 (by decide +kernel)
theorem item64119450211004707 : PrimeCert.Good 11 64119450211004707 :=
  composite 19 (by decide +kernel)
theorem item64203451086641407 : PrimeCert.Good 11 64203451086641407 :=
  composite 146889539 (by decide +kernel)
theorem item64236881260343023 : PrimeCert.Good 11 64236881260343023 :=
  composite 43 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr257707 : Nat.Prime 257707 := 
  lucas 5 [2, 3, 3, 103, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr103, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr135553883 : Nat.Prime 135553883 := 
  lucas 2 [2, 263, 257707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr263, pr257707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1626646597 : Nat.Prime 1626646597 := 
  lucas 6 [2, 2, 3, 135553883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr135553883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136638314149 : Nat.Prime 136638314149 := 
  lucas 2 [2, 2, 3, 7, 1626646597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1626646597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1212528399758227 : Nat.Prime 1212528399758227 := 
  lucas 2 [2, 3, 3, 17, 29, 136638314149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr29, pr136638314149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64264005187186039 : PrimeCert.Good 11 64264005187186039 :=
  fun _ => ⟨3, by decide, by decide, success [53, 1212528399758227] ⟨pr53, pr1212528399758227, trivial⟩ (by decide +kernel)⟩
theorem item64404536311251403 : PrimeCert.Good 11 64404536311251403 :=
  composite 71 (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr32653 : Nat.Prime 32653 := 
  lucas 2 [2, 2, 3, 3, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51031 : Nat.Prime 51031 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4751 : Nat.Prime 4751 := by norm_num
theorem pr6442357 : Nat.Prime 6442357 := 
  lucas 2 [2, 2, 3, 113, 4751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr113, pr4751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64409986019686507 : PrimeCert.Good 11 64409986019686507 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 32653, 51031, 6442357] ⟨pr2, pr3, pr32653, pr51031, pr6442357, trivial⟩ (by decide +kernel)⟩
theorem item64424619732710203 : PrimeCert.Good 11 64424619732710203 :=
  composite 229 (by decide +kernel)
theorem item64459466189191123 : PrimeCert.Good 11 64459466189191123 :=
  composite 61 (by decide +kernel)
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr22811 : Nat.Prime 22811 := 
  lucas 6 [2, 5, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr942431992783 : Nat.Prime 942431992783 := 
  lucas 10 [2, 3, 7, 17, 23, 23, 67, 167, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr23, pr23, pr67, pr167, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64493448562119103 : PrimeCert.Good 11 64493448562119103 :=
  fun _ => ⟨6, by decide, by decide, success [3, 22811, 942431992783] ⟨pr3, pr22811, pr942431992783, trivial⟩ (by decide +kernel)⟩
theorem item64501328280088879 : PrimeCert.Good 11 64501328280088879 :=
  composite 13099 (by decide +kernel)
theorem item64515529778301583 : PrimeCert.Good 11 64515529778301583 :=
  composite 4409 (by decide +kernel)
theorem item64547305895676787 : PrimeCert.Good 11 64547305895676787 :=
  composite 296360459 (by decide +kernel)
theorem item64562791394762539 : PrimeCert.Good 11 64562791394762539 :=
  composite 10771 (by decide +kernel)
theorem item64606037081405731 : PrimeCert.Good 11 64606037081405731 :=
  composite 29 (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1106317 : Nat.Prime 1106317 := 
  lucas 14 [2, 2, 3, 3, 79, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr79, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr556377467 : Nat.Prime 556377467 := 
  lucas 2 [2, 179, 1103, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr1103, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64630634266699351 : PrimeCert.Good 11 64630634266699351 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 7, 1106317, 556377467] ⟨pr3, pr5, pr7, pr1106317, pr556377467, trivial⟩ (by decide +kernel)⟩
theorem item64649260785113503 : PrimeCert.Good 11 64649260785113503 :=
  composite 97 (by decide +kernel)
theorem item64763230623519787 : PrimeCert.Good 11 64763230623519787 :=
  composite 313127 (by decide +kernel)
theorem pr21701 : Nat.Prime 21701 := 
  lucas 2 [2, 2, 5, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr135153829 : Nat.Prime 135153829 := 
  lucas 2 [2, 2, 3, 3, 173, 21701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr173, pr21701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr479421119 : Nat.Prime 479421119 := 
  lucas 7 [2, 11, 11, 41, 211, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr41, pr211, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64795599936314683 : PrimeCert.Good 11 64795599936314683 :=
  fun _ => ⟨5, by decide, by decide, success [135153829, 479421119] ⟨pr135153829, pr479421119, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [62584503998480251, 62587999543052887, 62588366460591451, 62590072029793387, 62625117230104003, 62633145150346327, 62701941260212531, 62708600737286827, 62728239579790579, 62744700532865551, 62836540816732531, 62851483381993027, 62929411332803107, 62966421825351739, 63003340692748051, 63015373859253523, 63017660588977483, 63027803331027439, 63063843264368179, 63111404080941451, 63115037578796407, 63119373726943123, 63132095151430603, 63144066878231623, 63195667711092079, 63218135731607287, 63242638727225623, 63245907631703887, 63275308241709103, 63278876899165831, 63360354040080127, 63420064725414931, 63445123715255179, 63505414039666831, 63513106456211287, 63606567125778379, 63619722131357851, 63646813450796083, 63652303022644123, 63672108605479879, 63844844959198951, 63848065061891023, 63875145897506707, 63899216018714707, 63920941174362031, 64020189603208939, 64032204745823407, 64036967539618627, 64112648158168387, 64119450211004707, 64203451086641407, 64236881260343023, 64264005187186039, 64404536311251403, 64409986019686507, 64424619732710203, 64459466189191123, 64493448562119103, 64501328280088879, 64515529778301583, 64547305895676787, 64562791394762539, 64606037081405731, 64630634266699351, 64649260785113503, 64763230623519787, 64795599936314683]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item62584503998480251 (
  cons item62587999543052887 (
  cons item62588366460591451 (
  cons item62590072029793387 (
  cons item62625117230104003 (
  cons item62633145150346327 (
  cons item62701941260212531 (
  cons item62708600737286827 (
  cons item62728239579790579 (
  cons item62744700532865551 (
  cons item62836540816732531 (
  cons item62851483381993027 (
  cons item62929411332803107 (
  cons item62966421825351739 (
  cons item63003340692748051 (
  cons item63015373859253523 (
  cons item63017660588977483 (
  cons item63027803331027439 (
  cons item63063843264368179 (
  cons item63111404080941451 (
  cons item63115037578796407 (
  cons item63119373726943123 (
  cons item63132095151430603 (
  cons item63144066878231623 (
  cons item63195667711092079 (
  cons item63218135731607287 (
  cons item63242638727225623 (
  cons item63245907631703887 (
  cons item63275308241709103 (
  cons item63278876899165831 (
  cons item63360354040080127 (
  cons item63420064725414931 (
  cons item63445123715255179 (
  cons item63505414039666831 (
  cons item63513106456211287 (
  cons item63606567125778379 (
  cons item63619722131357851 (
  cons item63646813450796083 (
  cons item63652303022644123 (
  cons item63672108605479879 (
  cons item63844844959198951 (
  cons item63848065061891023 (
  cons item63875145897506707 (
  cons item63899216018714707 (
  cons item63920941174362031 (
  cons item64020189603208939 (
  cons item64032204745823407 (
  cons item64036967539618627 (
  cons item64112648158168387 (
  cons item64119450211004707 (
  cons item64203451086641407 (
  cons item64236881260343023 (
  cons item64264005187186039 (
  cons item64404536311251403 (
  cons item64409986019686507 (
  cons item64424619732710203 (
  cons item64459466189191123 (
  cons item64493448562119103 (
  cons item64501328280088879 (
  cons item64515529778301583 (
  cons item64547305895676787 (
  cons item64562791394762539 (
  cons item64606037081405731 (
  cons item64630634266699351 (
  cons item64649260785113503 (
  cons item64763230623519787 (
  cons item64795599936314683 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b20
