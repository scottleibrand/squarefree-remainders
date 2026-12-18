import Basic
namespace Sieve.Rem7b25
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item79523735429072887 : PrimeCert.Good 11 79523735429072887 :=
  composite 107 (by decide +kernel)
theorem item79560565535676283 : PrimeCert.Good 11 79560565535676283 :=
  composite 461 (by decide +kernel)
theorem item79591375778894179 : PrimeCert.Good 11 79591375778894179 :=
  composite 401 (by decide +kernel)
theorem item79594963018992079 : PrimeCert.Good 11 79594963018992079 :=
  composite 61 (by decide +kernel)
theorem item79622932667871679 : PrimeCert.Good 11 79622932667871679 :=
  composite 13921 (by decide +kernel)
theorem item79635567011280739 : PrimeCert.Good 11 79635567011280739 :=
  composite 967 (by decide +kernel)
theorem item79651870546289731 : PrimeCert.Good 11 79651870546289731 :=
  composite 67 (by decide +kernel)
theorem item79672114354090003 : PrimeCert.Good 11 79672114354090003 :=
  composite 181 (by decide +kernel)
theorem item79706793169008331 : PrimeCert.Good 11 79706793169008331 :=
  composite 79 (by decide +kernel)
theorem item79745725759245883 : PrimeCert.Good 11 79745725759245883 :=
  composite 53 (by decide +kernel)
theorem item79785173207136139 : PrimeCert.Good 11 79785173207136139 :=
  composite 29 (by decide +kernel)
theorem item79803421314888751 : PrimeCert.Good 11 79803421314888751 :=
  composite 37 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1552169 : Nat.Prime 1552169 := 
  lucas 3 [2, 2, 2, 17, 101, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr101, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr15108813047 : Nat.Prime 15108813047 := 
  lucas 5 [2, 31, 157, 1552169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr157, pr1552169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr4170032400973 : Nat.Prime 4170032400973 := 
  lucas 2 [2, 2, 3, 23, 15108813047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr15108813047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr79856120478632951 : Nat.Prime 79856120478632951 := 
  lucas 13 [2, 5, 5, 383, 4170032400973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr383, pr4170032400973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item79856120478632983 : PrimeCert.Good 11 79856120478632983 :=
  fun _ => ⟨5, by decide, by decide, success [79856120478632951] ⟨pr79856120478632951, trivial⟩ (by decide +kernel)⟩
theorem item79876035423669139 : PrimeCert.Good 11 79876035423669139 :=
  composite 211 (by decide +kernel)
theorem item79934168589403507 : PrimeCert.Good 11 79934168589403507 :=
  composite 2089 (by decide +kernel)
theorem item80146603508578387 : PrimeCert.Good 11 80146603508578387 :=
  composite 11 (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr1126457 : Nat.Prime 1126457 := 
  lucas 3 [2, 2, 2, 139, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr139, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4091 : Nat.Prime 4091 := by norm_num
theorem pr31991621 : Nat.Prime 31991621 := 
  lucas 2 [2, 2, 5, 17, 23, 4091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr23, pr4091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr576594966668753 : Nat.Prime 576594966668753 := 
  lucas 3 [2, 2, 2, 2, 1126457, 31991621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1126457, pr31991621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80146700366957179 : PrimeCert.Good 11 80146700366957179 :=
  fun _ => ⟨9, by decide, by decide, success [139, 576594966668753] ⟨pr139, pr576594966668753, trivial⟩ (by decide +kernel)⟩
theorem item80168866920460987 : PrimeCert.Good 11 80168866920460987 :=
  composite 43 (by decide +kernel)
theorem item80227669409531827 : PrimeCert.Good 11 80227669409531827 :=
  composite 17 (by decide +kernel)
theorem item80243095840328779 : PrimeCert.Good 11 80243095840328779 :=
  composite 47 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr561599 : Nat.Prime 561599 := 
  lucas 11 [2, 227, 1237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr1237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr9720223 : Nat.Prime 9720223 := 
  lucas 3 [2, 3, 463, 3499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr463, pr3499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80283564566299987 : PrimeCert.Good 11 80283564566299987 :=
  fun _ => ⟨11, by decide, by decide, success [7, 11, 191, 561599, 9720223] ⟨pr7, pr11, pr191, pr561599, pr9720223, trivial⟩ (by decide +kernel)⟩
theorem item80305839052734283 : PrimeCert.Good 11 80305839052734283 :=
  composite 3271 (by decide +kernel)
theorem item80418729631276807 : PrimeCert.Good 11 80418729631276807 :=
  composite 5749 (by decide +kernel)
theorem item80453536180961407 : PrimeCert.Good 11 80453536180961407 :=
  composite 197 (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr483031 : Nat.Prime 483031 := 
  lucas 3 [2, 3, 3, 3, 5, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80465231888588527 : PrimeCert.Good 11 80465231888588527 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 541, 1657, 8849, 483031] ⟨pr3, pr7, pr541, pr1657, pr8849, pr483031, trivial⟩ (by decide +kernel)⟩
theorem item80499324023289151 : PrimeCert.Good 11 80499324023289151 :=
  composite 1763269 (by decide +kernel)
theorem item80500592649728455 : PrimeCert.Good 11 80500592649728455 :=
  composite 5 (by decide +kernel)
theorem item80524397635275031 : PrimeCert.Good 11 80524397635275031 :=
  composite 73 (by decide +kernel)
theorem item80530596195811423 : PrimeCert.Good 11 80530596195811423 :=
  composite 277 (by decide +kernel)
theorem item80558879765321707 : PrimeCert.Good 11 80558879765321707 :=
  composite 67 (by decide +kernel)
theorem item80559757557259639 : PrimeCert.Good 11 80559757557259639 :=
  composite 114043 (by decide +kernel)
theorem item80577673364221639 : PrimeCert.Good 11 80577673364221639 :=
  composite 14509351 (by decide +kernel)
theorem item80595461866216903 : PrimeCert.Good 11 80595461866216903 :=
  composite 77569 (by decide +kernel)
theorem item80614555746557407 : PrimeCert.Good 11 80614555746557407 :=
  composite 557 (by decide +kernel)
theorem item80629378402285483 : PrimeCert.Good 11 80629378402285483 :=
  composite 37 (by decide +kernel)
theorem item80633552467643683 : PrimeCert.Good 11 80633552467643683 :=
  composite 853 (by decide +kernel)
theorem item80705647791129103 : PrimeCert.Good 11 80705647791129103 :=
  composite 23 (by decide +kernel)
theorem item80740750966696879 : PrimeCert.Good 11 80740750966696879 :=
  composite 137 (by decide +kernel)
theorem item80795803316162839 : PrimeCert.Good 11 80795803316162839 :=
  composite 6733 (by decide +kernel)
theorem item80796851764150831 : PrimeCert.Good 11 80796851764150831 :=
  composite 271 (by decide +kernel)
theorem item80809706144259187 : PrimeCert.Good 11 80809706144259187 :=
  composite 41 (by decide +kernel)
theorem item80860762011277987 : PrimeCert.Good 11 80860762011277987 :=
  composite 61 (by decide +kernel)
theorem pr4673 : Nat.Prime 4673 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr97805891 : Nat.Prime 97805891 := 
  lucas 6 [2, 5, 7, 13, 23, 4673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr23, pr4673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3167 : Nat.Prime 3167 := by norm_num
theorem pr41348353 : Nat.Prime 41348353 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 3167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr3167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr165393413 : Nat.Prime 165393413 := 
  lucas 2 [2, 2, 41348353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41348353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80882250619979923 : PrimeCert.Good 11 80882250619979923 :=
  fun _ => ⟨3, by decide, by decide, success [5, 97805891, 165393413] ⟨pr5, pr97805891, pr165393413, trivial⟩ (by decide +kernel)⟩
theorem item80920495024356787 : PrimeCert.Good 11 80920495024356787 :=
  composite 17 (by decide +kernel)
theorem item80932039408951207 : PrimeCert.Good 11 80932039408951207 :=
  composite 41 (by decide +kernel)
theorem item80939763667892203 : PrimeCert.Good 11 80939763667892203 :=
  composite 47 (by decide +kernel)
theorem item80978992269717103 : PrimeCert.Good 11 80978992269717103 :=
  composite 189354731 (by decide +kernel)
theorem item81045868497557803 : PrimeCert.Good 11 81045868497557803 :=
  composite 7 (by decide +kernel)
theorem item81213768045793951 : PrimeCert.Good 11 81213768045793951 :=
  composite 5692763 (by decide +kernel)
theorem item81219631640280487 : PrimeCert.Good 11 81219631640280487 :=
  composite 10039 (by decide +kernel)
theorem item81220002479868823 : PrimeCert.Good 11 81220002479868823 :=
  composite 41 (by decide +kernel)
theorem item81287863075101139 : PrimeCert.Good 11 81287863075101139 :=
  composite 2753 (by decide +kernel)
theorem item81320957056460851 : PrimeCert.Good 11 81320957056460851 :=
  composite 4127 (by decide +kernel)
theorem item81359005276149451 : PrimeCert.Good 11 81359005276149451 :=
  composite 35035961 (by decide +kernel)
theorem item81365452763860339 : PrimeCert.Good 11 81365452763860339 :=
  composite 101 (by decide +kernel)
theorem item81415901747955679 : PrimeCert.Good 11 81415901747955679 :=
  composite 137 (by decide +kernel)
theorem item81433397985024031 : PrimeCert.Good 11 81433397985024031 :=
  composite 29 (by decide +kernel)
theorem item81524687235249679 : PrimeCert.Good 11 81524687235249679 :=
  composite 1374726649 (by decide +kernel)
theorem item81532423149191683 : PrimeCert.Good 11 81532423149191683 :=
  composite 3844277 (by decide +kernel)
theorem item81555168888181087 : PrimeCert.Good 11 81555168888181087 :=
  composite 11 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1340947 : Nat.Prime 1340947 := 
  lucas 2 [2, 3, 3, 23, 41, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr41, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4649 : Nat.Prime 4649 := by norm_num
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr51109 : Nat.Prime 51109 := 
  lucas 10 [2, 2, 3, 4259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204437 : Nat.Prime 204437 := 
  lucas 2 [2, 2, 51109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr51109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60827367233 : Nat.Prime 60827367233 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 4649, 204437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr4649, pr204437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81566275608989683 : PrimeCert.Good 11 81566275608989683 :=
  fun _ => ⟨5, by decide, by decide, success [1340947, 60827367233] ⟨pr1340947, pr60827367233, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr26801 : Nat.Prime 26801 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr4038007 : Nat.Prime 4038007 := 
  lucas 3 [2, 3, 7, 79, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr79, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37228583208809 : Nat.Prime 37228583208809 := 
  lucas 3 [2, 2, 2, 43, 26801, 4038007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr26801, pr4038007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81567825810500527 : PrimeCert.Good 11 81567825810500527 :=
  fun _ => ⟨3, by decide, by decide, success [7, 313, 37228583208809] ⟨pr7, pr313, pr37228583208809, trivial⟩ (by decide +kernel)⟩
theorem item81576915231105907 : PrimeCert.Good 11 81576915231105907 :=
  composite 14992259 (by decide +kernel)
theorem item81581311100923603 : PrimeCert.Good 11 81581311100923603 :=
  composite 41 (by decide +kernel)
theorem item81731299595040439 : PrimeCert.Good 11 81731299595040439 :=
  composite 61 (by decide +kernel)
theorem item81773844515881387 : PrimeCert.Good 11 81773844515881387 :=
  composite 7001 (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr92189 : Nat.Prime 92189 := 
  lucas 2 [2, 2, 19, 1213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr171263 : Nat.Prime 171263 := 
  lucas 5 [2, 7, 13, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81790843779672451 : PrimeCert.Good 11 81790843779672451 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 7, 103, 479, 92189, 171263] ⟨pr3, pr5, pr7, pr103, pr479, pr92189, pr171263, trivial⟩ (by decide +kernel)⟩
theorem item81875783063343679 : PrimeCert.Good 11 81875783063343679 :=
  composite 156979 (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr9157 : Nat.Prime 9157 := by norm_num
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr362312959004653 : Nat.Prime 362312959004653 := 
  lucas 2 [2, 2, 3, 19, 337, 419, 1229, 9157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr337, pr419, pr1229, pr9157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81882728735051579 : Nat.Prime 81882728735051579 := 
  lucas 2 [2, 113, 362312959004653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr362312959004653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81882728735051707 : PrimeCert.Good 11 81882728735051707 :=
  fun _ => ⟨7, by decide, by decide, success [81882728735051579] ⟨pr81882728735051579, trivial⟩ (by decide +kernel)⟩
theorem item81903035983561027 : PrimeCert.Good 11 81903035983561027 :=
  composite 37 (by decide +kernel)
theorem item82109362739341183 : PrimeCert.Good 11 82109362739341183 :=
  composite 79 (by decide +kernel)
theorem item82130157788183107 : PrimeCert.Good 11 82130157788183107 :=
  composite 17033 (by decide +kernel)
theorem item82147438870325935 : PrimeCert.Good 11 82147438870325935 :=
  composite 5 (by decide +kernel)
theorem item82150533324579427 : PrimeCert.Good 11 82150533324579427 :=
  composite 131 (by decide +kernel)
theorem item82187314378767151 : PrimeCert.Good 11 82187314378767151 :=
  composite 2384659 (by decide +kernel)
theorem item82199526962454007 : PrimeCert.Good 11 82199526962454007 :=
  composite 467 (by decide +kernel)
theorem item82217409706388023 : PrimeCert.Good 11 82217409706388023 :=
  composite 149 (by decide +kernel)
theorem item82229098622570467 : PrimeCert.Good 11 82229098622570467 :=
  composite 376889 (by decide +kernel)
theorem item82259675908718083 : PrimeCert.Good 11 82259675908718083 :=
  composite 31 (by decide +kernel)
theorem item82270785203378179 : PrimeCert.Good 11 82270785203378179 :=
  composite 73 (by decide +kernel)
theorem item82295857895685883 : PrimeCert.Good 11 82295857895685883 :=
  composite 1759 (by decide +kernel)
theorem item82307038170519439 : PrimeCert.Good 11 82307038170519439 :=
  composite 109 (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr6491 : Nat.Prime 6491 := by norm_num
theorem pr77893 : Nat.Prime 77893 := 
  lucas 2 [2, 2, 3, 6491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093150363 : Nat.Prime 1093150363 := 
  lucas 3 [2, 3, 2339, 77893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2339, pr77893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1311780435601 : Nat.Prime 1311780435601 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 5, 1093150363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr1093150363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr217755552309767 : Nat.Prime 217755552309767 := 
  lucas 5 [2, 83, 1311780435601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr1311780435601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3919599941575807 : Nat.Prime 3919599941575807 := 
  lucas 5 [2, 3, 3, 217755552309767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr217755552309767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item82311598773092203 : PrimeCert.Good 11 82311598773092203 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 3919599941575807] ⟨pr3, pr7, pr3919599941575807, trivial⟩ (by decide +kernel)⟩
theorem item82313370239280415 : PrimeCert.Good 11 82313370239280415 :=
  composite 5 (by decide +kernel)
theorem item82344845130300295 : PrimeCert.Good 11 82344845130300295 :=
  composite 5 (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr14639 : Nat.Prime 14639 := 
  lucas 11 [2, 13, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr644117 : Nat.Prime 644117 := 
  lucas 2 [2, 2, 11, 14639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr14639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr437999561 : Nat.Prime 437999561 := 
  lucas 3 [2, 2, 2, 5, 17, 644117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr644117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item82346580067331383 : PrimeCert.Good 11 82346580067331383 :=
  fun _ => ⟨6, by decide, by decide, success [3, 97, 431, 1499, 437999561] ⟨pr3, pr97, pr431, pr1499, pr437999561, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [79523735429072887, 79560565535676283, 79591375778894179, 79594963018992079, 79622932667871679, 79635567011280739, 79651870546289731, 79672114354090003, 79706793169008331, 79745725759245883, 79785173207136139, 79803421314888751, 79856120478632983, 79876035423669139, 79934168589403507, 80146603508578387, 80146700366957179, 80168866920460987, 80227669409531827, 80243095840328779, 80283564566299987, 80305839052734283, 80418729631276807, 80453536180961407, 80465231888588527, 80499324023289151, 80500592649728455, 80524397635275031, 80530596195811423, 80558879765321707, 80559757557259639, 80577673364221639, 80595461866216903, 80614555746557407, 80629378402285483, 80633552467643683, 80705647791129103, 80740750966696879, 80795803316162839, 80796851764150831, 80809706144259187, 80860762011277987, 80882250619979923, 80920495024356787, 80932039408951207, 80939763667892203, 80978992269717103, 81045868497557803, 81213768045793951, 81219631640280487, 81220002479868823, 81287863075101139, 81320957056460851, 81359005276149451, 81365452763860339, 81415901747955679, 81433397985024031, 81524687235249679, 81532423149191683, 81555168888181087, 81566275608989683, 81567825810500527, 81576915231105907, 81581311100923603, 81731299595040439, 81773844515881387, 81790843779672451, 81875783063343679, 81882728735051707, 81903035983561027, 82109362739341183, 82130157788183107, 82147438870325935, 82150533324579427, 82187314378767151, 82199526962454007, 82217409706388023, 82229098622570467, 82259675908718083, 82270785203378179, 82295857895685883, 82307038170519439, 82311598773092203, 82313370239280415, 82344845130300295, 82346580067331383]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item79523735429072887 (
  cons item79560565535676283 (
  cons item79591375778894179 (
  cons item79594963018992079 (
  cons item79622932667871679 (
  cons item79635567011280739 (
  cons item79651870546289731 (
  cons item79672114354090003 (
  cons item79706793169008331 (
  cons item79745725759245883 (
  cons item79785173207136139 (
  cons item79803421314888751 (
  cons item79856120478632983 (
  cons item79876035423669139 (
  cons item79934168589403507 (
  cons item80146603508578387 (
  cons item80146700366957179 (
  cons item80168866920460987 (
  cons item80227669409531827 (
  cons item80243095840328779 (
  cons item80283564566299987 (
  cons item80305839052734283 (
  cons item80418729631276807 (
  cons item80453536180961407 (
  cons item80465231888588527 (
  cons item80499324023289151 (
  cons item80500592649728455 (
  cons item80524397635275031 (
  cons item80530596195811423 (
  cons item80558879765321707 (
  cons item80559757557259639 (
  cons item80577673364221639 (
  cons item80595461866216903 (
  cons item80614555746557407 (
  cons item80629378402285483 (
  cons item80633552467643683 (
  cons item80705647791129103 (
  cons item80740750966696879 (
  cons item80795803316162839 (
  cons item80796851764150831 (
  cons item80809706144259187 (
  cons item80860762011277987 (
  cons item80882250619979923 (
  cons item80920495024356787 (
  cons item80932039408951207 (
  cons item80939763667892203 (
  cons item80978992269717103 (
  cons item81045868497557803 (
  cons item81213768045793951 (
  cons item81219631640280487 (
  cons item81220002479868823 (
  cons item81287863075101139 (
  cons item81320957056460851 (
  cons item81359005276149451 (
  cons item81365452763860339 (
  cons item81415901747955679 (
  cons item81433397985024031 (
  cons item81524687235249679 (
  cons item81532423149191683 (
  cons item81555168888181087 (
  cons item81566275608989683 (
  cons item81567825810500527 (
  cons item81576915231105907 (
  cons item81581311100923603 (
  cons item81731299595040439 (
  cons item81773844515881387 (
  cons item81790843779672451 (
  cons item81875783063343679 (
  cons item81882728735051707 (
  cons item81903035983561027 (
  cons item82109362739341183 (
  cons item82130157788183107 (
  cons item82147438870325935 (
  cons item82150533324579427 (
  cons item82187314378767151 (
  cons item82199526962454007 (
  cons item82217409706388023 (
  cons item82229098622570467 (
  cons item82259675908718083 (
  cons item82270785203378179 (
  cons item82295857895685883 (
  cons item82307038170519439 (
  cons item82311598773092203 (
  cons item82313370239280415 (
  cons item82344845130300295 (
  cons item82346580067331383 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b25
