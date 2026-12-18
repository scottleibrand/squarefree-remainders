import Basic
namespace Sieve.Rem7b30
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item95960557255390279 : PrimeCert.Good 11 95960557255390279 :=
  composite 19 (by decide +kernel)
theorem item95961267624030631 : PrimeCert.Good 11 95961267624030631 :=
  composite 335734961 (by decide +kernel)
theorem item95971954429380751 : PrimeCert.Good 11 95971954429380751 :=
  composite 683 (by decide +kernel)
theorem item96005304179494207 : PrimeCert.Good 11 96005304179494207 :=
  composite 23 (by decide +kernel)
theorem item96063753610563127 : PrimeCert.Good 11 96063753610563127 :=
  composite 1061 (by decide +kernel)
theorem item96077447793819223 : PrimeCert.Good 11 96077447793819223 :=
  composite 41 (by decide +kernel)
theorem item96079439464081207 : PrimeCert.Good 11 96079439464081207 :=
  composite 179 (by decide +kernel)
theorem item96129877843652839 : PrimeCert.Good 11 96129877843652839 :=
  composite 2814389 (by decide +kernel)
theorem item96199254204587251 : PrimeCert.Good 11 96199254204587251 :=
  composite 37 (by decide +kernel)
theorem item96229304387439379 : PrimeCert.Good 11 96229304387439379 :=
  composite 13 (by decide +kernel)
theorem item96299489380817923 : PrimeCert.Good 11 96299489380817923 :=
  composite 22143301 (by decide +kernel)
theorem item96418474754164819 : PrimeCert.Good 11 96418474754164819 :=
  composite 17 (by decide +kernel)
theorem item96443782093729051 : PrimeCert.Good 11 96443782093729051 :=
  composite 15669727 (by decide +kernel)
theorem item96465425852062051 : PrimeCert.Good 11 96465425852062051 :=
  composite 4093 (by decide +kernel)
theorem item96495958590312103 : PrimeCert.Good 11 96495958590312103 :=
  composite 131 (by decide +kernel)
theorem item96525172988853127 : PrimeCert.Good 11 96525172988853127 :=
  composite 41 (by decide +kernel)
theorem item96544249561965031 : PrimeCert.Good 11 96544249561965031 :=
  composite 277 (by decide +kernel)
theorem item96546847299312139 : PrimeCert.Good 11 96546847299312139 :=
  composite 31 (by decide +kernel)
theorem item96586066415002039 : PrimeCert.Good 11 96586066415002039 :=
  composite 106621 (by decide +kernel)
theorem item96596370541627639 : PrimeCert.Good 11 96596370541627639 :=
  composite 59 (by decide +kernel)
theorem item96602053047179803 : PrimeCert.Good 11 96602053047179803 :=
  composite 23 (by decide +kernel)
theorem item96612294910012639 : PrimeCert.Good 11 96612294910012639 :=
  composite 53 (by decide +kernel)
theorem item96626792873222179 : PrimeCert.Good 11 96626792873222179 :=
  composite 47 (by decide +kernel)
theorem item96638910341890039 : PrimeCert.Good 11 96638910341890039 :=
  composite 10409393 (by decide +kernel)
theorem item96698104882075951 : PrimeCert.Good 11 96698104882075951 :=
  composite 17 (by decide +kernel)
theorem item96707620819793887 : PrimeCert.Good 11 96707620819793887 :=
  composite 37 (by decide +kernel)
theorem item96731734006723831 : PrimeCert.Good 11 96731734006723831 :=
  composite 95021 (by decide +kernel)
theorem item96819541302796531 : PrimeCert.Good 11 96819541302796531 :=
  composite 11237029 (by decide +kernel)
theorem item96828686425935727 : PrimeCert.Good 11 96828686425935727 :=
  composite 43783 (by decide +kernel)
theorem item96853445809482679 : PrimeCert.Good 11 96853445809482679 :=
  composite 191 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr28493 : Nat.Prime 28493 := 
  lucas 2 [2, 2, 17, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19546199 : Nat.Prime 19546199 := 
  lucas 7 [2, 7, 7, 7, 28493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr7, pr28493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr279211 : Nat.Prime 279211 := 
  lucas 7 [2, 3, 5, 41, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46349027 : Nat.Prime 46349027 := 
  lucas 2 [2, 83, 279211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr279211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item96936361656226423 : PrimeCert.Good 11 96936361656226423 :=
  fun _ => ⟨9, by decide, by decide, success [107, 19546199, 46349027] ⟨pr107, pr19546199, pr46349027, trivial⟩ (by decide +kernel)⟩
theorem item96941644013651623 : PrimeCert.Good 11 96941644013651623 :=
  composite 571 (by decide +kernel)
theorem item96950172867733483 : PrimeCert.Good 11 96950172867733483 :=
  composite 283 (by decide +kernel)
theorem item97056409819225831 : PrimeCert.Good 11 97056409819225831 :=
  composite 13 (by decide +kernel)
theorem item97061543824332931 : PrimeCert.Good 11 97061543824332931 :=
  composite 2713 (by decide +kernel)
theorem item97121597627905783 : PrimeCert.Good 11 97121597627905783 :=
  composite 317 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr2085054841 : Nat.Prime 2085054841 := 
  lucas 23 [2, 2, 2, 3, 3, 5, 11, 181, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr181, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr437861516611 : Nat.Prime 437861516611 := 
  lucas 10 [2, 3, 5, 7, 2085054841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr2085054841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97147021105932739 : PrimeCert.Good 11 97147021105932739 :=
  fun _ => ⟨1, by decide, by decide, success [17, 31, 421, 437861516611] ⟨pr17, pr31, pr421, pr437861516611, trivial⟩ (by decide +kernel)⟩
theorem item97183867872704803 : PrimeCert.Good 11 97183867872704803 :=
  composite 853 (by decide +kernel)
theorem item97193129903312083 : PrimeCert.Good 11 97193129903312083 :=
  composite 107 (by decide +kernel)
theorem item97201168583930287 : PrimeCert.Good 11 97201168583930287 :=
  composite 1451 (by decide +kernel)
theorem item97211993031301579 : PrimeCert.Good 11 97211993031301579 :=
  composite 419 (by decide +kernel)
theorem item97278639018073531 : PrimeCert.Good 11 97278639018073531 :=
  composite 8640241 (by decide +kernel)
theorem item97283064216478939 : PrimeCert.Good 11 97283064216478939 :=
  composite 113 (by decide +kernel)
theorem item97312020865578079 : PrimeCert.Good 11 97312020865578079 :=
  composite 11 (by decide +kernel)
theorem item97334009194543783 : PrimeCert.Good 11 97334009194543783 :=
  composite 1800854513 (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr3253 : Nat.Prime 3253 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr15073 : Nat.Prime 15073 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33970954627 : Nat.Prime 33970954627 := 
  lucas 2 [2, 3, 3, 7, 31, 577, 15073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr31, pr577, pr15073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97357121068837039 : PrimeCert.Good 11 97357121068837039 :=
  fun _ => ⟨7, by decide, by decide, success [881, 3253, 33970954627] ⟨pr881, pr3253, pr33970954627, trivial⟩ (by decide +kernel)⟩
theorem item97364421190813939 : PrimeCert.Good 11 97364421190813939 :=
  composite 353 (by decide +kernel)
theorem item97387721159884387 : PrimeCert.Good 11 97387721159884387 :=
  composite 79817 (by decide +kernel)
theorem item97400264402304151 : PrimeCert.Good 11 97400264402304151 :=
  composite 19 (by decide +kernel)
theorem item97410643599268339 : PrimeCert.Good 11 97410643599268339 :=
  composite 1753 (by decide +kernel)
theorem item97429256664170839 : PrimeCert.Good 11 97429256664170839 :=
  composite 4759 (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr85159 : Nat.Prime 85159 := 
  lucas 3 [2, 3, 3, 3, 19, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr5103239 : Nat.Prime 5103239 := 
  lucas 7 [2, 7, 103, 3539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr103, pr3539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10206479 : Nat.Prime 10206479 := 
  lucas 31 [2, 5103239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5103239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9614503219 : Nat.Prime 9614503219 := 
  lucas 10 [2, 3, 157, 10206479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr10206479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97432616075591707 : PrimeCert.Good 11 97432616075591707 :=
  fun _ => ⟨3, by decide, by decide, success [7, 17, 85159, 9614503219] ⟨pr7, pr17, pr85159, pr9614503219, trivial⟩ (by decide +kernel)⟩
theorem item97463192832595339 : PrimeCert.Good 11 97463192832595339 :=
  composite 17 (by decide +kernel)
theorem item97499699747936683 : PrimeCert.Good 11 97499699747936683 :=
  composite 389 (by decide +kernel)
theorem item97511432281507339 : PrimeCert.Good 11 97511432281507339 :=
  composite 331 (by decide +kernel)
theorem item97569077573369203 : PrimeCert.Good 11 97569077573369203 :=
  composite 97 (by decide +kernel)
theorem item97613062111792879 : PrimeCert.Good 11 97613062111792879 :=
  composite 419 (by decide +kernel)
theorem item97613469521173483 : PrimeCert.Good 11 97613469521173483 :=
  composite 31531 (by decide +kernel)
theorem item97727936632815679 : PrimeCert.Good 11 97727936632815679 :=
  composite 81269933 (by decide +kernel)
theorem item97763449233848407 : PrimeCert.Good 11 97763449233848407 :=
  composite 97 (by decide +kernel)
theorem item97768696378204051 : PrimeCert.Good 11 97768696378204051 :=
  composite 67 (by decide +kernel)
theorem item97773496111922551 : PrimeCert.Good 11 97773496111922551 :=
  composite 197 (by decide +kernel)
theorem pr9323 : Nat.Prime 9323 := by norm_num
theorem pr895009 : Nat.Prime 895009 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 9323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr9323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr6174131 : Nat.Prime 6174131 := 
  lucas 2 [2, 5, 101, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr101, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr13969482309188513 : Nat.Prime 13969482309188513 := 
  lucas 3 [2, 2, 2, 2, 2, 79, 895009, 6174131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr79, pr895009, pr6174131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97786376164321639 : PrimeCert.Good 11 97786376164321639 :=
  fun _ => ⟨11, by decide, by decide, success [7, 13969482309188513] ⟨pr7, pr13969482309188513, trivial⟩ (by decide +kernel)⟩
theorem item97877678770850479 : PrimeCert.Good 11 97877678770850479 :=
  composite 104239621 (by decide +kernel)
theorem pr26951 : Nat.Prime 26951 := 
  lucas 7 [2, 5, 5, 7, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr174620137 : Nat.Prime 174620137 := 
  lucas 10 [2, 2, 2, 3, 29, 89, 2819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr89, pr2819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr1210816029959 : Nat.Prime 1210816029959 := 
  lucas 7 [2, 3467, 174620137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3467, pr174620137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97898108470275031 : PrimeCert.Good 11 97898108470275031 :=
  fun _ => ⟨2, by decide, by decide, success [3, 26951, 1210816029959] ⟨pr3, pr26951, pr1210816029959, trivial⟩ (by decide +kernel)⟩
theorem item97935710179473223 : PrimeCert.Good 11 97935710179473223 :=
  composite 113161 (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr187669 : Nat.Prime 187669 := 
  lucas 2 [2, 2, 3, 3, 13, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr11579 : Nat.Prime 11579 := 
  lucas 2 [2, 7, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3844229 : Nat.Prime 3844229 := 
  lucas 2 [2, 2, 83, 11579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr83, pr11579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7688459 : Nat.Prime 7688459 := 
  lucas 2 [2, 3844229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3844229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15376919 : Nat.Prime 15376919 := 
  lucas 17 [2, 7688459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7688459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97957496995924651 : PrimeCert.Good 11 97957496995924651 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 31, 73, 187669, 15376919] ⟨pr3, pr5, pr31, pr73, pr187669, pr15376919, trivial⟩ (by decide +kernel)⟩
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr14295694494551 : Nat.Prime 14295694494551 := 
  lucas 7 [2, 5, 5, 7, 47, 313, 1031, 2693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr47, pr313, pr1031, pr2693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97968394371160051 : PrimeCert.Good 11 97968394371160051 :=
  fun _ => ⟨11, by decide, by decide, success [7, 11, 89, 14295694494551] ⟨pr7, pr11, pr89, pr14295694494551, trivial⟩ (by decide +kernel)⟩
theorem item97979672391014779 : PrimeCert.Good 11 97979672391014779 :=
  composite 139 (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr13669 : Nat.Prime 13669 := 
  lucas 6 [2, 2, 3, 17, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr1288361 : Nat.Prime 1288361 := 
  lucas 3 [2, 2, 2, 5, 31, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr31, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr377412471341 : Nat.Prime 377412471341 := 
  lucas 2 [2, 2, 5, 97, 151, 1288361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr97, pr151, pr1288361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98018170344442483 : PrimeCert.Good 11 98018170344442483 :=
  fun _ => ⟨5, by decide, by decide, success [19, 13669, 377412471341] ⟨pr19, pr13669, pr377412471341, trivial⟩ (by decide +kernel)⟩
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr4513 : Nat.Prime 4513 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr51029456783 : Nat.Prime 51029456783 := 
  lucas 5 [2, 23, 409, 601, 4513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr409, pr601, pr4513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98077952553987823 : PrimeCert.Good 11 98077952553987823 :=
  fun _ => ⟨1, by decide, by decide, success [577, 3331, 51029456783] ⟨pr577, pr3331, pr51029456783, trivial⟩ (by decide +kernel)⟩
theorem item98128228696520083 : PrimeCert.Good 11 98128228696520083 :=
  composite 60706759 (by decide +kernel)
theorem item98160424189630783 : PrimeCert.Good 11 98160424189630783 :=
  composite 15271 (by decide +kernel)
theorem pr58901 : Nat.Prime 58901 := 
  lucas 2 [2, 2, 5, 5, 19, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr19, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294033793 : Nat.Prime 294033793 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 13, 58901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr58901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr9991856353727 : Nat.Prime 9991856353727 := 
  lucas 5 [2, 13, 1307, 294033793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1307, pr294033793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr779364795590707 : Nat.Prime 779364795590707 := 
  lucas 2 [2, 3, 13, 9991856353727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr9991856353727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4676188773544243 : Nat.Prime 4676188773544243 := 
  lucas 3 [2, 3, 779364795590707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr779364795590707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98199964244429107 : PrimeCert.Good 11 98199964244429107 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 4676188773544243] ⟨pr3, pr7, pr4676188773544243, trivial⟩ (by decide +kernel)⟩
theorem item98223425159599303 : PrimeCert.Good 11 98223425159599303 :=
  composite 17 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr126989 : Nat.Prime 126989 := 
  lucas 2 [2, 2, 53, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr32143 : Nat.Prime 32143 := 
  lucas 6 [2, 3, 11, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1358491753 : Nat.Prime 1358491753 := 
  lucas 5 [2, 2, 2, 3, 3, 587, 32143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr587, pr32143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr774340299211 : Nat.Prime 774340299211 := 
  lucas 3 [2, 3, 5, 19, 1358491753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr1358491753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98332700256505807 : PrimeCert.Good 11 98332700256505807 :=
  fun _ => ⟨7, by decide, by decide, success [126989, 774340299211] ⟨pr126989, pr774340299211, trivial⟩ (by decide +kernel)⟩
theorem item98345632868694439 : PrimeCert.Good 11 98345632868694439 :=
  composite 139 (by decide +kernel)
theorem item98400277065112387 : PrimeCert.Good 11 98400277065112387 :=
  composite 149057 (by decide +kernel)
def entries : List ℕ := [95960557255390279, 95961267624030631, 95971954429380751, 96005304179494207, 96063753610563127, 96077447793819223, 96079439464081207, 96129877843652839, 96199254204587251, 96229304387439379, 96299489380817923, 96418474754164819, 96443782093729051, 96465425852062051, 96495958590312103, 96525172988853127, 96544249561965031, 96546847299312139, 96586066415002039, 96596370541627639, 96602053047179803, 96612294910012639, 96626792873222179, 96638910341890039, 96698104882075951, 96707620819793887, 96731734006723831, 96819541302796531, 96828686425935727, 96853445809482679, 96936361656226423, 96941644013651623, 96950172867733483, 97056409819225831, 97061543824332931, 97121597627905783, 97147021105932739, 97183867872704803, 97193129903312083, 97201168583930287, 97211993031301579, 97278639018073531, 97283064216478939, 97312020865578079, 97334009194543783, 97357121068837039, 97364421190813939, 97387721159884387, 97400264402304151, 97410643599268339, 97429256664170839, 97432616075591707, 97463192832595339, 97499699747936683, 97511432281507339, 97569077573369203, 97613062111792879, 97613469521173483, 97727936632815679, 97763449233848407, 97768696378204051, 97773496111922551, 97786376164321639, 97877678770850479, 97898108470275031, 97935710179473223, 97957496995924651, 97968394371160051, 97979672391014779, 98018170344442483, 98077952553987823, 98128228696520083, 98160424189630783, 98199964244429107, 98223425159599303, 98332700256505807, 98345632868694439, 98400277065112387]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item95960557255390279 (
  cons item95961267624030631 (
  cons item95971954429380751 (
  cons item96005304179494207 (
  cons item96063753610563127 (
  cons item96077447793819223 (
  cons item96079439464081207 (
  cons item96129877843652839 (
  cons item96199254204587251 (
  cons item96229304387439379 (
  cons item96299489380817923 (
  cons item96418474754164819 (
  cons item96443782093729051 (
  cons item96465425852062051 (
  cons item96495958590312103 (
  cons item96525172988853127 (
  cons item96544249561965031 (
  cons item96546847299312139 (
  cons item96586066415002039 (
  cons item96596370541627639 (
  cons item96602053047179803 (
  cons item96612294910012639 (
  cons item96626792873222179 (
  cons item96638910341890039 (
  cons item96698104882075951 (
  cons item96707620819793887 (
  cons item96731734006723831 (
  cons item96819541302796531 (
  cons item96828686425935727 (
  cons item96853445809482679 (
  cons item96936361656226423 (
  cons item96941644013651623 (
  cons item96950172867733483 (
  cons item97056409819225831 (
  cons item97061543824332931 (
  cons item97121597627905783 (
  cons item97147021105932739 (
  cons item97183867872704803 (
  cons item97193129903312083 (
  cons item97201168583930287 (
  cons item97211993031301579 (
  cons item97278639018073531 (
  cons item97283064216478939 (
  cons item97312020865578079 (
  cons item97334009194543783 (
  cons item97357121068837039 (
  cons item97364421190813939 (
  cons item97387721159884387 (
  cons item97400264402304151 (
  cons item97410643599268339 (
  cons item97429256664170839 (
  cons item97432616075591707 (
  cons item97463192832595339 (
  cons item97499699747936683 (
  cons item97511432281507339 (
  cons item97569077573369203 (
  cons item97613062111792879 (
  cons item97613469521173483 (
  cons item97727936632815679 (
  cons item97763449233848407 (
  cons item97768696378204051 (
  cons item97773496111922551 (
  cons item97786376164321639 (
  cons item97877678770850479 (
  cons item97898108470275031 (
  cons item97935710179473223 (
  cons item97957496995924651 (
  cons item97968394371160051 (
  cons item97979672391014779 (
  cons item98018170344442483 (
  cons item98077952553987823 (
  cons item98128228696520083 (
  cons item98160424189630783 (
  cons item98199964244429107 (
  cons item98223425159599303 (
  cons item98332700256505807 (
  cons item98345632868694439 (
  cons item98400277065112387 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b30
