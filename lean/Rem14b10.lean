import Basic
namespace Sieve.Rem14b10
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr71443 : Nat.Prime 71443 := 
  lucas 11 [2, 3, 3, 3, 3, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr199754629 : Nat.Prime 199754629 := 
  lucas 6 [2, 2, 3, 233, 71443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr233, pr71443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71911666441 : Nat.Prime 71911666441 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 199754629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr199754629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item130505220345460423 : Certify.Good 14 130505220345460423 :=
  ⟨6, by decide, by decide, by decide, success [3, 7, 89, 971, 71911666441] ⟨pr3, pr7, pr89, pr971, pr71911666441, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr60383 : Nat.Prime 60383 := 
  lucas 5 [2, 7, 19, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr845363 : Nat.Prime 845363 := 
  lucas 2 [2, 7, 60383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr60383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr15737 : Nat.Prime 15737 := 
  lucas 3 [2, 2, 2, 7, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1888441 : Nat.Prime 1888441 := 
  lucas 29 [2, 2, 2, 3, 5, 15737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr15737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr226612921 : Nat.Prime 226612921 := 
  lucas 7 [2, 2, 2, 3, 5, 1888441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1888441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item131225572433696287 : Certify.Good 14 131225572433696287 :=
  ⟨5, by decide, by decide, by decide, success [5, 137, 845363, 226612921] ⟨pr5, pr137, pr845363, pr226612921, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr87724841 : Nat.Prime 87724841 := 
  lucas 3 [2, 2, 2, 5, 7, 173, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr173, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr24738405163 : Nat.Prime 24738405163 := 
  lucas 2 [2, 3, 47, 87724841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr87724841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr26380342590478637 : Nat.Prime 26380342590478637 := 
  lucas 2 [2, 2, 23, 67, 173, 24738405163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr67, pr173, pr24738405163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item131901712952393441 : Certify.Good 14 131901712952393441 :=
  ⟨8, by decide, by decide, by decide, success [5, 26380342590478637] ⟨pr5, pr26380342590478637, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr25969 : Nat.Prime 25969 := 
  lucas 7 [2, 2, 2, 2, 3, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr80473 : Nat.Prime 80473 := 
  lucas 5 [2, 2, 2, 3, 7, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item132318048689788781 : Certify.Good 14 132318048689788781 :=
  ⟨3, by decide, by decide, by decide, success [3, 7, 109, 139, 199, 25969, 80473] ⟨pr3, pr7, pr109, pr139, pr199, pr25969, pr80473, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr665053 : Nat.Prime 665053 := 
  lucas 2 [2, 2, 3, 157, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr157, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr13381 : Nat.Prime 13381 := 
  lucas 10 [2, 2, 3, 5, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1940111191 : Nat.Prime 1940111191 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 179, 13381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr179, pr13381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item132898507094536733 : Certify.Good 14 132898507094536733 :=
  ⟨6, by decide, by decide, by decide, success [103, 665053, 1940111191] ⟨pr103, pr665053, pr1940111191, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr5521 : Nat.Prime 5521 := by norm_num
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr33071 : Nat.Prime 33071 := 
  lucas 11 [2, 5, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198427 : Nat.Prime 198427 := 
  lucas 2 [2, 3, 33071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr33071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item133351185300934603 : Certify.Good 14 133351185300934603 :=
  ⟨1, by decide, by decide, by decide, success [7, 11, 13, 277, 439, 5521, 198427] ⟨pr7, pr11, pr13, pr277, pr439, pr5521, pr198427, trivial⟩ (by decide +kernel)⟩
theorem pr12979 : Nat.Prime 12979 := 
  lucas 2 [2, 3, 3, 7, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36433 : Nat.Prime 36433 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr1422749 : Nat.Prime 1422749 := 
  lucas 2 [2, 2, 401, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr401, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item133880563513256449 : Certify.Good 14 133880563513256449 :=
  ⟨13, by decide, by decide, by decide, success [199, 12979, 36433, 1422749] ⟨pr199, pr12979, pr36433, pr1422749, trivial⟩ (by decide +kernel)⟩
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr14827 : Nat.Prime 14827 := 
  lucas 2 [2, 3, 7, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr275357 : Nat.Prime 275357 := 
  lucas 2 [2, 2, 23, 41, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr41, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1503449221 : Nat.Prime 1503449221 := 
  lucas 2 [2, 2, 3, 5, 7, 13, 275357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr13, pr275357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item135689222417781737 : Certify.Good 14 135689222417781737 :=
  ⟨3, by decide, by decide, by decide, success [3, 2029, 14827, 1503449221] ⟨pr3, pr2029, pr14827, pr1503449221, trivial⟩ (by decide +kernel)⟩
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr61961 : Nat.Prime 61961 := 
  lucas 3 [2, 2, 2, 5, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123923 : Nat.Prime 123923 := 
  lucas 2 [2, 61961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247847 : Nat.Prime 247847 := 
  lucas 5 [2, 123923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr123923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3469859 : Nat.Prime 3469859 := 
  lucas 6 [2, 7, 247847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr247847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr61096833130049 : Nat.Prime 61096833130049 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 29, 53, 179, 3469859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr29, pr53, pr179, pr3469859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item135696066381847021 : Certify.Good 14 135696066381847021 :=
  ⟨13, by decide, by decide, by decide, success [2221, 61096833130049] ⟨pr2221, pr61096833130049, trivial⟩ (by decide +kernel)⟩
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr4688069 : Nat.Prime 4688069 := 
  lucas 2 [2, 2, 7, 11, 31, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr31, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9931 : Nat.Prime 9931 := by norm_num
theorem pr62945352299129 : Nat.Prime 62945352299129 := 
  lucas 3 [2, 2, 2, 13, 13, 9931, 4688069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr13, pr9931, pr4688069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9064130731074577 : Nat.Prime 9064130731074577 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 62945352299129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr62945352299129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item135961960966118687 : Certify.Good 14 135961960966118687 :=
  ⟨5, by decide, by decide, by decide, success [3, 5, 9064130731074577] ⟨pr3, pr5, pr9064130731074577, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr258264047 : Nat.Prime 258264047 := 
  lucas 5 [2, 163, 577, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr577, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr15823 : Nat.Prime 15823 := 
  lucas 3 [2, 3, 3, 3, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130768384501793 : Nat.Prime 130768384501793 := 
  lucas 3 [2, 2, 2, 2, 2, 15823, 258264047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr15823, pr258264047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item136129888266366577 : Certify.Good 14 136129888266366577 :=
  ⟨6, by decide, by decide, by decide, success [3, 347, 130768384501793] ⟨pr3, pr347, pr130768384501793, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr16421 : Nat.Prime 16421 := 
  lucas 2 [2, 2, 5, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32843 : Nat.Prime 32843 := 
  lucas 2 [2, 16421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65687 : Nat.Prime 65687 := 
  lucas 5 [2, 32843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr415796822131 : Nat.Prime 415796822131 := 
  lucas 3 [2, 3, 5, 19, 263, 1367, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr263, pr1367, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item136562229276595049 : Certify.Good 14 136562229276595049 :=
  ⟨6, by decide, by decide, by decide, success [5, 65687, 415796822131] ⟨pr5, pr65687, pr415796822131, trivial⟩ (by decide +kernel)⟩
theorem pr6263 : Nat.Prime 6263 := by norm_num
theorem pr12527 : Nat.Prime 12527 := 
  lucas 5 [2, 6263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr14230673 : Nat.Prime 14230673 := 
  lucas 3 [2, 2, 2, 2, 71, 12527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr71, pr12527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr101359 : Nat.Prime 101359 := 
  lucas 3 [2, 3, 3, 3, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1371792707 : Nat.Prime 1371792707 := 
  lucas 2 [2, 67, 101, 101359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr101, pr101359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item136650734059712933 : Certify.Good 14 136650734059712933 :=
  ⟨8, by decide, by decide, by decide, success [7, 14230673, 1371792707] ⟨pr7, pr14230673, pr1371792707, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr3868591 : Nat.Prime 3868591 := 
  lucas 3 [2, 3, 5, 11, 19, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr19, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr6876071 : Nat.Prime 6876071 := 
  lucas 11 [2, 5, 281, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr281, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item137020238594085127 : Certify.Good 14 137020238594085127 :=
  ⟨4, by decide, by decide, by decide, success [3, 17, 101, 3868591, 6876071] ⟨pr3, pr17, pr101, pr3868591, pr6876071, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr26993 : Nat.Prime 26993 := 
  lucas 3 [2, 2, 2, 2, 7, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53987 : Nat.Prime 53987 := 
  lucas 2 [2, 26993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr26993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr154621 : Nat.Prime 154621 := 
  lucas 7 [2, 2, 3, 3, 5, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr16476371 : Nat.Prime 16476371 := 
  lucas 6 [2, 5, 1153, 1429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1153, pr1429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item137536901152628933 : Certify.Good 14 137536901152628933 :=
  ⟨4, by decide, by decide, by decide, success [53987, 154621, 16476371] ⟨pr53987, pr154621, pr16476371, trivial⟩ (by decide +kernel)⟩
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr26863 : Nat.Prime 26863 := 
  lucas 5 [2, 3, 11, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1719233 : Nat.Prime 1719233 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 26863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr26863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr1610494951217 : Nat.Prime 1610494951217 := 
  lucas 3 [2, 2, 2, 2, 127, 461, 1719233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr127, pr461, pr1719233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item137792337531191687 : Certify.Good 14 137792337531191687 :=
  ⟨14, by decide, by decide, by decide, success [67, 1277, 1610494951217] ⟨pr67, pr1277, pr1610494951217, trivial⟩ (by decide +kernel)⟩
theorem pr22129 : Nat.Prime 22129 := 
  lucas 19 [2, 2, 2, 2, 3, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2003 : Nat.Prime 2003 := by norm_num
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr346122089527 : Nat.Prime 346122089527 := 
  lucas 3 [2, 3, 109, 163, 1621, 2003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr163, pr1621, pr2003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2076732537163 : Nat.Prime 2076732537163 := 
  lucas 2 [2, 3, 346122089527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr346122089527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item137868042944640089 : Certify.Good 14 137868042944640089 :=
  ⟨3, by decide, by decide, by decide, success [3, 22129, 2076732537163] ⟨pr3, pr22129, pr2076732537163, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr3637 : Nat.Prime 3637 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr4335071189 : Nat.Prime 4335071189 := 
  lucas 2 [2, 2, 7, 23, 53, 107, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr53, pr107, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item138320854790971837 : Certify.Good 14 138320854790971837 :=
  ⟨11, by decide, by decide, by decide, success [31, 283, 3637, 4335071189] ⟨pr31, pr283, pr3637, pr4335071189, trivial⟩ (by decide +kernel)⟩
theorem pr7757 : Nat.Prime 7757 := by norm_num
theorem pr320273 : Nat.Prime 320273 := 
  lucas 3 [2, 2, 2, 2, 37, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42967 : Nat.Prime 42967 := 
  lucas 3 [2, 3, 3, 7, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr171869 : Nat.Prime 171869 := 
  lucas 2 [2, 2, 42967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr42967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr330270001423 : Nat.Prime 330270001423 := 
  lucas 3 [2, 3, 171869, 320273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr171869, pr320273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17834580076843 : Nat.Prime 17834580076843 := 
  lucas 2 [2, 3, 3, 3, 330270001423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr330270001423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item138342837656073199 : Certify.Good 14 138342837656073199 :=
  ⟨11, by decide, by decide, by decide, success [7757, 17834580076843] ⟨pr7757, pr17834580076843, trivial⟩ (by decide +kernel)⟩
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr21787 : Nat.Prime 21787 := 
  lucas 23 [2, 3, 3631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87149 : Nat.Prime 87149 := 
  lucas 2 [2, 2, 21787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr12467153 : Nat.Prime 12467153 := 
  lucas 3 [2, 2, 2, 2, 373, 2089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr373, pr2089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3316262699 : Nat.Prime 3316262699 := 
  lucas 2 [2, 7, 19, 12467153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr12467153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6632525399 : Nat.Prime 6632525399 := 
  lucas 11 [2, 3316262699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3316262699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53060203193 : Nat.Prime 53060203193 := 
  lucas 3 [2, 2, 2, 6632525399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr6632525399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1591806095791 : Nat.Prime 1591806095791 := 
  lucas 3 [2, 3, 5, 53060203193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr53060203193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item138724309442090371 : Certify.Good 14 138724309442090371 :=
  ⟨9, by decide, by decide, by decide, success [87149, 1591806095791] ⟨pr87149, pr1591806095791, trivial⟩ (by decide +kernel)⟩
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr41547094993 : Nat.Prime 41547094993 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 13, 29, 71, 3593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr29, pr71, pr3593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr393617177963683 : Nat.Prime 393617177963683 := 
  lucas 5 [2, 3, 1579, 41547094993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1579, pr41547094993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item138946863821180227 : Certify.Good 14 138946863821180227 :=
  ⟨7, by decide, by decide, by decide, success [353, 393617177963683] ⟨pr353, pr393617177963683, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr5801 : Nat.Prime 5801 := by norm_num
theorem pr317987617 : Nat.Prime 317987617 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 571, 5801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr571, pr5801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr255662044069 : Nat.Prime 255662044069 := 
  lucas 2 [2, 2, 3, 67, 317987617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr67, pr317987617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item140792320682666221 : Certify.Good 14 140792320682666221 :=
  ⟨7, by decide, by decide, by decide, success [7, 151, 521, 255662044069] ⟨pr7, pr151, pr521, pr255662044069, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [130505220345460423, 131225572433696287, 131901712952393441, 132318048689788781, 132898507094536733, 133351185300934603, 133880563513256449, 135689222417781737, 135696066381847021, 135961960966118687, 136129888266366577, 136562229276595049, 136650734059712933, 137020238594085127, 137536901152628933, 137792337531191687, 137868042944640089, 138320854790971837, 138342837656073199, 138724309442090371, 138946863821180227, 140792320682666221]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item130505220345460423 (
  cons item131225572433696287 (
  cons item131901712952393441 (
  cons item132318048689788781 (
  cons item132898507094536733 (
  cons item133351185300934603 (
  cons item133880563513256449 (
  cons item135689222417781737 (
  cons item135696066381847021 (
  cons item135961960966118687 (
  cons item136129888266366577 (
  cons item136562229276595049 (
  cons item136650734059712933 (
  cons item137020238594085127 (
  cons item137536901152628933 (
  cons item137792337531191687 (
  cons item137868042944640089 (
  cons item138320854790971837 (
  cons item138342837656073199 (
  cons item138724309442090371 (
  cons item138946863821180227 (
  cons item140792320682666221 (nil))))))))))))))))))))))
end Sieve.Rem14b10
