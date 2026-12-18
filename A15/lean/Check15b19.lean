import Extra
namespace Sieve.Check15b19
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr21011 : Nat.Prime 21011 := 
  lucas 2 [2, 5, 11, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42023 : Nat.Prime 42023 := 
  lucas 5 [2, 21011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr21011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr878681 : Nat.Prime 878681 := 
  lucas 3 [2, 2, 2, 5, 11, 1997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr1997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2421644837 : Nat.Prime 2421644837 := 
  lucas 2 [2, 2, 13, 53, 878681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr53, pr878681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item482059767527133989 : Extra.Classified 482059767527133989 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [3, 1579, 42023, 2421644837] ⟨pr3, pr1579, pr42023, pr2421644837, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr3407 : Nat.Prime 3407 := by norm_num
theorem pr4679 : Nat.Prime 4679 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr673513 : Nat.Prime 673513 := 
  lucas 5 [2, 2, 2, 3, 7, 19, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr19, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item482561362772437153 : Extra.Classified 482561362772437153 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 89, 101, 3407, 4679, 673513] ⟨pr5, pr89, pr101, pr3407, pr4679, pr673513, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr270931 : Nat.Prime 270931 := 
  lucas 10 [2, 3, 5, 11, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10837241 : Nat.Prime 10837241 := 
  lucas 3 [2, 2, 2, 5, 270931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr270931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46144755433181 : Nat.Prime 46144755433181 := 
  lucas 3 [2, 2, 5, 211, 1009, 10837241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr211, pr1009, pr10837241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item484012339738635541 : Extra.Classified 484012339738635541 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 617, 46144755433181] ⟨pr17, pr617, pr46144755433181, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr741077 : Nat.Prime 741077 := 
  lucas 2 [2, 2, 7, 7, 19, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr293572871 : Nat.Prime 293572871 := 
  lucas 7 [2, 5, 61, 113, 4259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr113, pr4259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587145743 : Nat.Prime 587145743 := 
  lucas 5 [2, 293572871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr293572871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item484288789038941891 : Extra.Classified 484288789038941891 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 53, 741077, 587145743] ⟨pr3, pr7, pr53, pr741077, pr587145743, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr121553 : Nat.Prime 121553 := 
  lucas 3 [2, 2, 2, 2, 71, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr71, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2271883 : Nat.Prime 2271883 := 
  lucas 2 [2, 3, 79, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr354413749 : Nat.Prime 354413749 := 
  lucas 2 [2, 2, 3, 13, 2271883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr2271883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3994951778729 : Nat.Prime 3994951778729 := 
  lucas 3 [2, 2, 2, 1409, 354413749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1409, pr354413749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item485598373559850233 : Extra.Classified 485598373559850233 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [121553, 3994951778729] ⟨pr121553, pr3994951778729, trivial⟩ (by decide +kernel)⟩
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr17789 : Nat.Prime 17789 := 
  lucas 2 [2, 2, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr2273 : Nat.Prime 2273 := by norm_num
theorem pr604619 : Nat.Prime 604619 := 
  lucas 6 [2, 7, 19, 2273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr2273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1209239 : Nat.Prime 1209239 := 
  lucas 11 [2, 604619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr604619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr497130245291 : Nat.Prime 497130245291 := 
  lucas 2 [2, 5, 7, 7, 839, 1209239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr839, pr1209239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item486389746341487949 : Extra.Classified 486389746341487949 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 11, 17789, 497130245291] ⟨pr5, pr11, pr17789, pr497130245291, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr37897 : Nat.Prime 37897 := 
  lucas 5 [2, 2, 2, 3, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr464437 : Nat.Prime 464437 := 
  lucas 5 [2, 2, 3, 3, 7, 19, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr19, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1046840999 : Nat.Prime 1046840999 := 
  lucas 7 [2, 7, 7, 23, 464437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr23, pr464437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item487292813804210341 : Extra.Classified 487292813804210341 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [71, 173, 37897, 1046840999] ⟨pr71, pr173, pr37897, pr1046840999, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr59119 : Nat.Prime 59119 := 
  lucas 3 [2, 3, 59, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr195781 : Nat.Prime 195781 := 
  lucas 2 [2, 2, 3, 5, 13, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr42196069 : Nat.Prime 42196069 := 
  lucas 2 [2, 2, 3, 3, 479, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr479, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item488393207950056887 : Extra.Classified 488393207950056887 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [59119, 195781, 42196069] ⟨pr59119, pr195781, pr42196069, trivial⟩ (by decide +kernel)⟩
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr189713 : Nat.Prime 189713 := 
  lucas 3 [2, 2, 2, 2, 71, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr71, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5233 : Nat.Prime 5233 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr52183477 : Nat.Prime 52183477 := 
  lucas 2 [2, 2, 3, 3, 277, 5233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr277, pr5233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item488569173907156483 : Extra.Classified 488569173907156483 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 2903, 189713, 52183477] ⟨pr17, pr2903, pr189713, pr52183477, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1359214159 : Nat.Prime 1359214159 := 
  lucas 3 [2, 3, 17, 31, 409, 1051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr31, pr409, pr1051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item488687842249020283 : Extra.Classified 488687842249020283 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 73, 109, 1291, 1359214159] ⟨pr5, pr7, pr73, pr109, pr1291, pr1359214159, trivial⟩ (by decide +kernel)⟩
theorem pr7639 : Nat.Prime 7639 := by norm_num
theorem pr763901 : Nat.Prime 763901 := 
  lucas 2 [2, 2, 5, 5, 7639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1527803 : Nat.Prime 1527803 := 
  lucas 2 [2, 763901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr763901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr54049 : Nat.Prime 54049 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14809427 : Nat.Prime 14809427 := 
  lucas 2 [2, 137, 54049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr54049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr266569687 : Nat.Prime 266569687 := 
  lucas 3 [2, 3, 3, 14809427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr14809427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32581277400612881 : Nat.Prime 32581277400612881 := 
  lucas 3 [2, 2, 2, 2, 5, 1527803, 266569687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr1527803, pr266569687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item488719161009197311 : Extra.Classified 488719161009197311 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 32581277400612881] ⟨pr3, pr5, pr32581277400612881, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr465901 : Nat.Prime 465901 := 
  lucas 10 [2, 2, 3, 5, 5, 1553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr1553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr511417 : Nat.Prime 511417 := 
  lucas 5 [2, 2, 2, 3, 3, 7103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3068503 : Nat.Prime 3068503 := 
  lucas 5 [2, 3, 511417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr511417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5173496059 : Nat.Prime 5173496059 := 
  lucas 2 [2, 3, 281, 3068503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr281, pr3068503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item489298408438984789 : Extra.Classified 489298408438984789 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 29, 465901, 5173496059] ⟨pr7, pr29, pr465901, pr5173496059, trivial⟩ (by decide +kernel)⟩
theorem pr4999 : Nat.Prime 4999 := by norm_num
theorem pr49991 : Nat.Prime 49991 := 
  lucas 7 [2, 5, 4999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr3527 : Nat.Prime 3527 := by norm_num
theorem pr3758505227 : Nat.Prime 3758505227 := 
  lucas 5 [2, 7, 103, 739, 3527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr103, pr739, pr3527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1303 : Nat.Prime 1303 := by norm_num
theorem pr9794664621563 : Nat.Prime 9794664621563 := 
  lucas 2 [2, 1303, 3758505227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1303, pr3758505227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item489645079096555937 : Extra.Classified 489645079096555937 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [49991, 9794664621563] ⟨pr49991, pr9794664621563, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr31357 : Nat.Prime 31357 := 
  lucas 2 [2, 2, 3, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7681 : Nat.Prime 7681 := by norm_num
theorem pr1013893 : Nat.Prime 1013893 := 
  lucas 2 [2, 2, 3, 11, 7681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr7681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10909 : Nat.Prime 10909 := 
  lucas 2 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5149049 : Nat.Prime 5149049 := 
  lucas 3 [2, 2, 2, 59, 10909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr59, pr10909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item491105626865539771 : Extra.Classified 491105626865539771 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 31357, 1013893, 5149049] ⟨pr3, pr31357, pr1013893, pr5149049, trivial⟩ (by decide +kernel)⟩
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr4217 : Nat.Prime 4217 := by norm_num
theorem pr249211 : Nat.Prime 249211 := 
  lucas 3 [2, 3, 3, 3, 5, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11962129 : Nat.Prime 11962129 := 
  lucas 17 [2, 2, 2, 2, 3, 249211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr249211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42274163887 : Nat.Prime 42274163887 := 
  lucas 5 [2, 3, 19, 31, 11962129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr31, pr11962129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item491490801100348627 : Extra.Classified 491490801100348627 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 919, 4217, 42274163887] ⟨pr3, pr919, pr4217, pr42274163887, trivial⟩ (by decide +kernel)⟩
theorem pr21577 : Nat.Prime 21577 := 
  lucas 5 [2, 2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5696329 : Nat.Prime 5696329 := 
  lucas 19 [2, 2, 2, 3, 11, 21577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr21577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr915041 : Nat.Prime 915041 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 7, 19, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr19, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr28768889041 : Nat.Prime 28768889041 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 131, 915041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr131, pr915041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item491631170826091979 : Extra.Classified 491631170826091979 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5696329, 28768889041] ⟨pr3, pr5696329, pr28768889041, trivial⟩ (by decide +kernel)⟩
theorem pr2473 : Nat.Prime 2473 := by norm_num
theorem pr6689 : Nat.Prime 6689 := by norm_num
theorem pr3665573 : Nat.Prime 3665573 := 
  lucas 2 [2, 2, 137, 6689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr137, pr6689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr117911 : Nat.Prime 117911 := 
  lucas 19 [2, 5, 13, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198817233881381 : Nat.Prime 198817233881381 := 
  lucas 2 [2, 2, 5, 23, 117911, 3665573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr117911, pr3665573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item491675019388655341 : Extra.Classified 491675019388655341 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [2473, 198817233881381] ⟨pr2473, pr198817233881381, trivial⟩ (by decide +kernel)⟩
theorem pr53593 : Nat.Prime 53593 := 
  lucas 5 [2, 2, 2, 3, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214373 : Nat.Prime 214373 := 
  lucas 2 [2, 2, 53593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17911 : Nat.Prime 17911 := 
  lucas 3 [2, 3, 3, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179111 : Nat.Prime 179111 := 
  lucas 7 [2, 5, 17911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr358223 : Nat.Prime 358223 := 
  lucas 5 [2, 179111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr26783 : Nat.Prime 26783 := 
  lucas 5 [2, 7, 1913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2142641 : Nat.Prime 2142641 := 
  lucas 3 [2, 2, 2, 2, 5, 26783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr26783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item493621671155496241 : Extra.Classified 493621671155496241 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 214373, 358223, 2142641] ⟨pr3, pr214373, pr358223, pr2142641, trivial⟩ (by decide +kernel)⟩
theorem pr11447 : Nat.Prime 11447 := 
  lucas 5 [2, 59, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18964429150913 : Nat.Prime 18964429150913 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 17, 19, 107, 107, 11447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr17, pr19, pr107, pr107, pr11447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr455146299621913 : Nat.Prime 455146299621913 := 
  lucas 5 [2, 2, 2, 3, 18964429150913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr18964429150913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item493833735089775733 : Extra.Classified 493833735089775733 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 31, 455146299621913] ⟨pr5, pr7, pr31, pr455146299621913, trivial⟩ (by decide +kernel)⟩
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr22051 : Nat.Prime 22051 := 
  lucas 3 [2, 3, 3, 5, 5, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4233793 : Nat.Prime 4233793 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 22051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr22051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2128141454209 : Nat.Prime 2128141454209 := 
  lucas 23 [2, 2, 2, 2, 2, 2, 2, 3, 7, 11, 17, 4233793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr17, pr4233793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38306546175763 : Nat.Prime 38306546175763 := 
  lucas 5 [2, 3, 3, 2128141454209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2128141454209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item493962912936464141 : Extra.Classified 493962912936464141 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 2579, 38306546175763] ⟨pr5, pr2579, pr38306546175763, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr72211 : Nat.Prime 72211 := 
  lucas 2 [2, 3, 5, 29, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr1643539 : Nat.Prime 1643539 := 
  lucas 3 [2, 3, 13, 19, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item494048573309044307 : Extra.Classified 494048573309044307 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 17, 113, 197, 72211, 1643539] ⟨pr11, pr17, pr113, pr197, pr72211, pr1643539, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr28961 : Nat.Prime 28961 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr764399 : Nat.Prime 764399 := 
  lucas 11 [2, 31, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1528799 : Nat.Prime 1528799 := 
  lucas 17 [2, 764399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr764399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94785539 : Nat.Prime 94785539 := 
  lucas 2 [2, 31, 1528799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr1528799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189571079 : Nat.Prime 189571079 := 
  lucas 11 [2, 94785539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr94785539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr45007 : Nat.Prime 45007 := 
  lucas 3 [2, 3, 13, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17064051105107 : Nat.Prime 17064051105107 := 
  lucas 2 [2, 45007, 189571079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr45007, pr189571079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item494191984055004083 : Extra.Classified 494191984055004083 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [28961, 17064051105107] ⟨pr28961, pr17064051105107, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr222707 : Nat.Prime 222707 := 
  lucas 2 [2, 11, 53, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr10358203 : Nat.Prime 10358203 := 
  lucas 2 [2, 3, 17, 173, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr173, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73819018096673 : Nat.Prime 73819018096673 := 
  lucas 3 [2, 2, 2, 2, 2, 222707, 10358203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr222707, pr10358203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item494365964193419089 : Extra.Classified 494365964193419089 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [37, 181, 73819018096673] ⟨pr37, pr181, pr73819018096673, trivial⟩ (by decide +kernel)⟩
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr3789899 : Nat.Prime 3789899 := 
  lucas 2 [2, 7, 167, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr167, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr133633 : Nat.Prime 133633 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64143841 : Nat.Prime 64143841 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 5, 133633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr133633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item494705811484298257 : Extra.Classified 494705811484298257 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 11, 37, 3789899, 64143841] ⟨pr5, pr11, pr37, pr3789899, pr64143841, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [482059767527133989, 482561362772437153, 484012339738635541, 484288789038941891, 485598373559850233, 486389746341487949, 487292813804210341, 488393207950056887, 488569173907156483, 488687842249020283, 488719161009197311, 489298408438984789, 489645079096555937, 491105626865539771, 491490801100348627, 491631170826091979, 491675019388655341, 493621671155496241, 493833735089775733, 493962912936464141, 494048573309044307, 494191984055004083, 494365964193419089, 494705811484298257]
theorem checked : Safe Extra.Classified entries :=
  cons item482059767527133989 (
  cons item482561362772437153 (
  cons item484012339738635541 (
  cons item484288789038941891 (
  cons item485598373559850233 (
  cons item486389746341487949 (
  cons item487292813804210341 (
  cons item488393207950056887 (
  cons item488569173907156483 (
  cons item488687842249020283 (
  cons item488719161009197311 (
  cons item489298408438984789 (
  cons item489645079096555937 (
  cons item491105626865539771 (
  cons item491490801100348627 (
  cons item491631170826091979 (
  cons item491675019388655341 (
  cons item493621671155496241 (
  cons item493833735089775733 (
  cons item493962912936464141 (
  cons item494048573309044307 (
  cons item494191984055004083 (
  cons item494365964193419089 (
  cons item494705811484298257 (nil))))))))))))))))))))))))
end Sieve.Check15b19
