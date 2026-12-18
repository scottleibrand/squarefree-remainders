import Extra
namespace Sieve.Check15b5
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr660493 : Nat.Prime 660493 := 
  lucas 2 [2, 2, 3, 3, 7, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr26419721 : Nat.Prime 26419721 := 
  lucas 3 [2, 2, 2, 5, 660493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr660493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37410324937 : Nat.Prime 37410324937 := 
  lucas 7 [2, 2, 2, 3, 59, 26419721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr59, pr26419721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr3918581895851003 : Nat.Prime 3918581895851003 := 
  lucas 2 [2, 83, 631, 37410324937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr631, pr37410324937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item286056478397131411 : Extra.Classified 286056478397131411 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [73, 3918581895851003] ⟨pr73, pr3918581895851003, trivial⟩ (by decide +kernel)⟩
theorem pr8699 : Nat.Prime 8699 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr7477 : Nat.Prime 7477 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr10975351276499 : Nat.Prime 10975351276499 := 
  lucas 2 [2, 7, 61, 881, 1951, 7477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61, pr881, pr1951, pr7477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item286423742262798499 : Extra.Classified 286423742262798499 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 8699, 10975351276499] ⟨pr3, pr8699, pr10975351276499, trivial⟩ (by decide +kernel)⟩
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr12647 : Nat.Prime 12647 := 
  lucas 5 [2, 6323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2160360541 : Nat.Prime 2160360541 := 
  lucas 10 [2, 2, 3, 3, 5, 13, 73, 12647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr73, pr12647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item287344087685881753 : Extra.Classified 287344087685881753 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 2477, 2557, 2160360541] ⟨pr3, pr7, pr2477, pr2557, pr2160360541, trivial⟩ (by decide +kernel)⟩
theorem pr5167 : Nat.Prime 5167 := by norm_num
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr13723 : Nat.Prime 13723 := 
  lucas 2 [2, 3, 2287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr116442719 : Nat.Prime 116442719 := 
  lucas 7 [2, 7, 7, 929, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr929, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item288980080111407521 : Extra.Classified 288980080111407521 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 5167, 13723, 116442719] ⟨pr5, pr7, pr5167, pr13723, pr116442719, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr22153 : Nat.Prime 22153 := 
  lucas 5 [2, 2, 2, 3, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr531673 : Nat.Prime 531673 := 
  lucas 5 [2, 2, 2, 3, 22153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr22153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2963 : Nat.Prime 2963 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr752603 : Nat.Prime 752603 := 
  lucas 2 [2, 127, 2963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr2963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr493707569 : Nat.Prime 493707569 := 
  lucas 3 [2, 2, 2, 2, 41, 752603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr41, pr752603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item289002573750563653 : Extra.Classified 289002573750563653 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 367, 531673, 493707569] ⟨pr3, pr367, pr531673, pr493707569, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr5879 : Nat.Prime 5879 := by norm_num
theorem pr102118231 : Nat.Prime 102118231 := 
  lucas 12 [2, 3, 3, 5, 193, 5879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr193, pr5879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr12471643 : Nat.Prime 12471643 := 
  lucas 3 [2, 3, 3, 17, 53, 769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr53, pr769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr947844869 : Nat.Prime 947844869 := 
  lucas 2 [2, 2, 19, 12471643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr12471643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item290376723854121241 : Extra.Classified 290376723854121241 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 102118231, 947844869] ⟨pr3, pr102118231, pr947844869, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr44089 : Nat.Prime 44089 := 
  lucas 13 [2, 2, 2, 3, 11, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176357 : Nat.Prime 176357 := 
  lucas 2 [2, 2, 44089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr44089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1913 : Nat.Prime 1913 := by norm_num
theorem pr11578570695121 : Nat.Prime 11578570695121 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 11, 13, 1913, 176357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr11, pr13, pr1913, pr176357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item290888431573525139 : Extra.Classified 290888431573525139 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 37, 97, 11578570695121] ⟨pr7, pr37, pr97, pr11578570695121, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr221953 : Nat.Prime 221953 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 2, 3, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3559 : Nat.Prime 3559 := by norm_num
theorem pr19588643467 : Nat.Prime 19588643467 := 
  lucas 5 [2, 3, 7, 7, 97, 193, 3559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr97, pr193, pr3559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item291299798289881441 : Extra.Classified 291299798289881441 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [67, 221953, 19588643467] ⟨pr67, pr221953, pr19588643467, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr14897 : Nat.Prime 14897 := 
  lucas 3 [2, 2, 2, 2, 7, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7789 : Nat.Prime 7789 := by norm_num
theorem pr6397 : Nat.Prime 6397 := by norm_num
theorem pr17040571687 : Nat.Prime 17040571687 := 
  lucas 5 [2, 3, 3, 19, 6397, 7789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr6397, pr7789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item291677552488004123 : Extra.Classified 291677552488004123 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 383, 14897, 17040571687] ⟨pr3, pr383, pr14897, pr17040571687, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr189271 : Nat.Prime 189271 := 
  lucas 3 [2, 3, 3, 3, 5, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr50651 : Nat.Prime 50651 := 
  lucas 2 [2, 5, 5, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr13896169865986237 : Nat.Prime 13896169865986237 := 
  lucas 2 [2, 2, 3, 199, 607, 50651, 189271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr199, pr607, pr50651, pr189271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item291819567185715073 : Extra.Classified 291819567185715073 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 13896169865986237] ⟨pr3, pr7, pr13896169865986237, trivial⟩ (by decide +kernel)⟩
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr11483 : Nat.Prime 11483 := 
  lucas 2 [2, 5741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr108470393 : Nat.Prime 108470393 := 
  lucas 5 [2, 2, 2, 19, 19, 23, 23, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr19, pr23, pr23, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6508223581 : Nat.Prime 6508223581 := 
  lucas 2 [2, 2, 3, 5, 108470393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr108470393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr13900511236795879 : Nat.Prime 13900511236795879 := 
  lucas 3 [2, 3, 31, 11483, 6508223581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr11483, pr6508223581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item291910735972713523 : Extra.Classified 291910735972713523 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 13900511236795879] ⟨pr3, pr7, pr13900511236795879, trivial⟩ (by decide +kernel)⟩
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr20416199 : Nat.Prime 20416199 := 
  lucas 11 [2, 11, 383, 2423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr383, pr2423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13007 : Nat.Prime 13007 := 
  lucas 5 [2, 7, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9625181 : Nat.Prime 9625181 := 
  lucas 2 [2, 2, 5, 37, 13007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr13007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr115502173 : Nat.Prime 115502173 := 
  lucas 2 [2, 2, 3, 9625181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9625181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14322269453 : Nat.Prime 14322269453 := 
  lucas 3 [2, 2, 31, 115502173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr115502173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item292406303284085531 : Extra.Classified 292406303284085531 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [20416199, 14322269453] ⟨pr20416199, pr14322269453, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr143107 : Nat.Prime 143107 := 
  lucas 3 [2, 3, 17, 23, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr23, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr1461291050047 : Nat.Prime 1461291050047 := 
  lucas 17 [2, 3, 1063, 1601, 143107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1063, pr1601, pr143107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item294144736755012725 : Extra.Classified 294144736755012725 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 229, 293, 1461291050047] ⟨pr3, pr229, pr293, pr1461291050047, trivial⟩ (by decide +kernel)⟩
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr12097 : Nat.Prime 12097 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1887133 : Nat.Prime 1887133 := 
  lucas 2 [2, 2, 3, 13, 12097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr12097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1177570993 : Nat.Prime 1177570993 := 
  lucas 10 [2, 2, 2, 2, 3, 13, 1887133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr1887133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24181 : Nat.Prime 24181 := 
  lucas 17 [2, 2, 3, 5, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr294145140397301891 : Nat.Prime 294145140397301891 := 
  lucas 2 [2, 5, 1033, 24181, 1177570993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1033, pr24181, pr1177570993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item294145140397301923 : Extra.Classified 294145140397301923 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [294145140397301891] ⟨pr294145140397301891, trivial⟩ (by decide +kernel)⟩
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr19937 : Nat.Prime 19937 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr37021 : Nat.Prime 37021 := 
  lucas 6 [2, 2, 3, 5, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item294284808748939387 : Extra.Classified 294284808748939387 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 13, 2113, 2903, 19937, 37021] ⟨pr5, pr13, pr2113, pr2903, pr19937, pr37021, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr7193 : Nat.Prime 7193 := by norm_num
theorem pr14387 : Nat.Prime 14387 := 
  lucas 2 [2, 7193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46987943 : Nat.Prime 46987943 := 
  lucas 5 [2, 23, 71, 14387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr71, pr14387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr20956622579 : Nat.Prime 20956622579 := 
  lucas 2 [2, 223, 46987943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr46987943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41913245159 : Nat.Prime 41913245159 := 
  lucas 7 [2, 20956622579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20956622579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item295895062588728289 : Extra.Classified 295895062588728289 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 151, 6679, 41913245159] ⟨pr7, pr151, pr6679, pr41913245159, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr122777 : Nat.Prime 122777 := 
  lucas 3 [2, 2, 2, 103, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr103, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr36277 : Nat.Prime 36277 := 
  lucas 2 [2, 2, 3, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145109 : Nat.Prime 145109 := 
  lucas 2 [2, 2, 36277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr36277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item297118922202021539 : Extra.Classified 297118922202021539 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 103, 1741, 122777, 145109] ⟨pr3, pr31, pr103, pr1741, pr122777, pr145109, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr8681 : Nat.Prime 8681 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1825217 : Nat.Prime 1825217 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item297424023103026877 : Extra.Classified 297424023103026877 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 47, 67, 1987, 8681, 1825217] ⟨pr3, pr47, pr67, pr1987, pr8681, pr1825217, trivial⟩ (by decide +kernel)⟩
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr67187 : Nat.Prime 67187 := 
  lucas 2 [2, 7, 4799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3263675713 : Nat.Prime 3263675713 := 
  lucas 15 [2, 2, 2, 2, 2, 2, 3, 11, 23, 67187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr23, pr67187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11743 : Nat.Prime 11743 := 
  lucas 3 [2, 3, 19, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr459904126773109 : Nat.Prime 459904126773109 := 
  lucas 2 [2, 2, 3, 11743, 3263675713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11743, pr3263675713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr298017874148974633 : Nat.Prime 298017874148974633 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 459904126773109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr459904126773109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item298017874148978729 : Extra.Classified 298017874148978729 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [298017874148974633] ⟨pr298017874148974633, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr1473959 : Nat.Prime 1473959 := 
  lucas 11 [2, 233, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11791673 : Nat.Prime 11791673 := 
  lucas 3 [2, 2, 2, 1473959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1473959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr403783 : Nat.Prime 403783 := 
  lucas 5 [2, 3, 173, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr173, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4845397 : Nat.Prime 4845397 := 
  lucas 2 [2, 2, 3, 403783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr403783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr42622961386469027 : Nat.Prime 42622961386469027 := 
  lucas 2 [2, 373, 4845397, 11791673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr373, pr4845397, pr11791673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item298360729705283221 : Extra.Classified 298360729705283221 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 42622961386469027] ⟨pr7, pr42622961386469027, trivial⟩ (by decide +kernel)⟩
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134053 : Nat.Prime 134053 := 
  lucas 2 [2, 2, 3, 11171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr536213 : Nat.Prime 536213 := 
  lucas 2 [2, 2, 134053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr134053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37076984099 : Nat.Prime 37076984099 := 
  lucas 2 [2, 7, 11, 449, 536213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr449, pr536213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item299199804890845457 : Extra.Classified 299199804890845457 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 149, 2579, 37076984099] ⟨pr3, pr7, pr149, pr2579, pr37076984099, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr78583 : Nat.Prime 78583 := 
  lucas 3 [2, 3, 7, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5500811 : Nat.Prime 5500811 := 
  lucas 2 [2, 5, 7, 78583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr78583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2640389281 : Nat.Prime 2640389281 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 5, 5500811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5500811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95054014117 : Nat.Prime 95054014117 := 
  lucas 2 [2, 2, 3, 3, 2640389281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr2640389281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item299608826686572757 : Extra.Classified 299608826686572757 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 311, 2027, 95054014117] ⟨pr5, pr311, pr2027, pr95054014117, trivial⟩ (by decide +kernel)⟩
theorem pr4363 : Nat.Prime 4363 := by norm_num
theorem pr8081 : Nat.Prime 8081 := by norm_num
theorem pr630319 : Nat.Prime 630319 := 
  lucas 3 [2, 3, 13, 8081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr8081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr173087 : Nat.Prime 173087 := 
  lucas 5 [2, 37, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109044811 : Nat.Prime 109044811 := 
  lucas 17 [2, 3, 3, 5, 7, 173087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr173087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item299882149788405431 : Extra.Classified 299882149788405431 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [4363, 630319, 109044811] ⟨pr4363, pr630319, pr109044811, trivial⟩ (by decide +kernel)⟩
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr283639 : Nat.Prime 283639 := 
  lucas 6 [2, 3, 41, 1153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr1153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr1712203 : Nat.Prime 1712203 := 
  lucas 2 [2, 3, 139, 2053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr2053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr44111 : Nat.Prime 44111 := 
  lucas 7 [2, 5, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151053973067 : Nat.Prime 151053973067 := 
  lucas 2 [2, 44111, 1712203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr44111, pr1712203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item299913585067263883 : Extra.Classified 299913585067263883 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 283639, 151053973067] ⟨pr7, pr283639, pr151053973067, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [286056478397131411, 286423742262798499, 287344087685881753, 288980080111407521, 289002573750563653, 290376723854121241, 290888431573525139, 291299798289881441, 291677552488004123, 291819567185715073, 291910735972713523, 292406303284085531, 294144736755012725, 294145140397301923, 294284808748939387, 295895062588728289, 297118922202021539, 297424023103026877, 298017874148978729, 298360729705283221, 299199804890845457, 299608826686572757, 299882149788405431, 299913585067263883]
theorem checked : Safe Extra.Classified entries :=
  cons item286056478397131411 (
  cons item286423742262798499 (
  cons item287344087685881753 (
  cons item288980080111407521 (
  cons item289002573750563653 (
  cons item290376723854121241 (
  cons item290888431573525139 (
  cons item291299798289881441 (
  cons item291677552488004123 (
  cons item291819567185715073 (
  cons item291910735972713523 (
  cons item292406303284085531 (
  cons item294144736755012725 (
  cons item294145140397301923 (
  cons item294284808748939387 (
  cons item295895062588728289 (
  cons item297118922202021539 (
  cons item297424023103026877 (
  cons item298017874148978729 (
  cons item298360729705283221 (
  cons item299199804890845457 (
  cons item299608826686572757 (
  cons item299882149788405431 (
  cons item299913585067263883 (nil))))))))))))))))))))))))
end Sieve.Check15b5
