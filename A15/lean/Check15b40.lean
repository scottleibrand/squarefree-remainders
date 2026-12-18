import Extra
namespace Sieve.Check15b40
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr65213 : Nat.Prime 65213 := 
  lucas 2 [2, 2, 7, 17, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr2560653659 : Nat.Prime 2560653659 := 
  lucas 2 [2, 29, 677, 65213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr677, pr65213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item819829776168067387 : Extra.Classified 819829776168067387 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 67, 313, 727, 2560653659] ⟨pr3, pr7, pr67, pr313, pr727, pr2560653659, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr8803 : Nat.Prime 8803 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr27543477823 : Nat.Prime 27543477823 := 
  lucas 3 [2, 3, 7, 23, 41, 79, 8803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr41, pr79, pr8803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3745912983929 : Nat.Prime 3745912983929 := 
  lucas 3 [2, 2, 2, 17, 27543477823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr27543477823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23441923453427683 : Nat.Prime 23441923453427683 := 
  lucas 2 [2, 3, 7, 149, 3745912983929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr149, pr3745912983929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item820467320869969033 : Extra.Classified 820467320869969033 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 23441923453427683] ⟨pr5, pr7, pr23441923453427683, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr1999 : Nat.Prime 1999 := by norm_num
theorem pr19991 : Nat.Prime 19991 := 
  lucas 11 [2, 5, 1999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39983 : Nat.Prime 39983 := 
  lucas 5 [2, 19991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79967 : Nat.Prime 79967 := 
  lucas 5 [2, 39983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4478153 : Nat.Prime 4478153 := 
  lucas 3 [2, 2, 2, 7, 79967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr79967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2212207583 : Nat.Prime 2212207583 := 
  lucas 5 [2, 13, 19, 4478153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr4478153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4424415167 : Nat.Prime 4424415167 := 
  lucas 5 [2, 2212207583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2212207583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item820551085622559103 : Extra.Classified 820551085622559103 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 29, 73, 2503, 4424415167] ⟨pr5, pr7, pr29, pr73, pr2503, pr4424415167, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr60029 : Nat.Prime 60029 := 
  lucas 2 [2, 2, 43, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr13999 : Nat.Prime 13999 := 
  lucas 3 [2, 3, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5333 : Nat.Prime 5333 := by norm_num
theorem pr13677400021069 : Nat.Prime 13677400021069 := 
  lucas 6 [2, 2, 3, 3, 7, 727, 5333, 13999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr727, pr5333, pr13999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item821040645864753049 : Extra.Classified 821040645864753049 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [60029, 13677400021069] ⟨pr60029, pr13677400021069, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr19919 : Nat.Prime 19919 := 
  lucas 7 [2, 23, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr37337 : Nat.Prime 37337 := 
  lucas 3 [2, 2, 2, 13, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7121 : Nat.Prime 7121 := by norm_num
theorem pr42727 : Nat.Prime 42727 := 
  lucas 3 [2, 3, 7121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item821905401880425073 : Extra.Classified 821905401880425073 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 739, 19919, 37337, 42727] ⟨pr5, pr7, pr739, pr19919, pr37337, pr42727, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr244217 : Nat.Prime 244217 := 
  lucas 5 [2, 2, 2, 7, 7, 7, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr7, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr23497 : Nat.Prime 23497 := 
  lucas 5 [2, 2, 2, 3, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174206759 : Nat.Prime 174206759 := 
  lucas 11 [2, 11, 337, 23497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr337, pr23497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1121891527961 : Nat.Prime 1121891527961 := 
  lucas 6 [2, 2, 2, 5, 7, 23, 174206759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr23, pr174206759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item821954949852155123 : Extra.Classified 821954949852155123 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 244217, 1121891527961] ⟨pr3, pr244217, pr1121891527961, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr169649 : Nat.Prime 169649 := 
  lucas 3 [2, 2, 2, 2, 23, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr100811 : Nat.Prime 100811 := 
  lucas 2 [2, 5, 17, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr201623 : Nat.Prime 201623 := 
  lucas 5 [2, 100811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr100811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366953861 : Nat.Prime 366953861 := 
  lucas 2 [2, 2, 5, 7, 13, 201623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr13, pr201623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item822304573655299949 : Extra.Classified 822304573655299949 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 37, 169649, 366953861] ⟨pr3, pr7, pr17, pr37, pr169649, pr366953861, trivial⟩ (by decide +kernel)⟩
theorem pr6089 : Nat.Prime 6089 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2408683 : Nat.Prime 2408683 := 
  lucas 2 [2, 3, 29, 109, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr109, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr7511054007293 : Nat.Prime 7511054007293 := 
  lucas 2 [2, 2, 11, 131, 541, 2408683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr131, pr541, pr2408683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274408847102442463 : Nat.Prime 274408847102442463 := 
  lucas 5 [2, 3, 6089, 7511054007293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6089, pr7511054007293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item823226541307327453 : Extra.Classified 823226541307327453 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 274408847102442463] ⟨pr3, pr274408847102442463, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr3299 : Nat.Prime 3299 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr86421445751 : Nat.Prime 86421445751 := 
  lucas 7 [2, 5, 5, 5, 37, 1979, 4721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr37, pr1979, pr4721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item824806883197664273 : Extra.Classified 824806883197664273 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 263, 3299, 86421445751] ⟨pr11, pr263, pr3299, pr86421445751, trivial⟩ (by decide +kernel)⟩
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr35152081 : Nat.Prime 35152081 := 
  lucas 19 [2, 2, 2, 2, 3, 5, 149, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr149, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr29411 : Nat.Prime 29411 := 
  lucas 2 [2, 5, 17, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176467 : Nat.Prime 176467 := 
  lucas 3 [2, 3, 29411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33528731 : Nat.Prime 33528731 := 
  lucas 2 [2, 5, 19, 176467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr176467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23572093358784221 : Nat.Prime 23572093358784221 := 
  lucas 2 [2, 2, 5, 33528731, 35152081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr33528731, pr35152081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item825023267557447799 : Extra.Classified 825023267557447799 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 23572093358784221] ⟨pr5, pr7, pr23572093358784221, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr8573 : Nat.Prime 8573 := by norm_num
theorem pr76753 : Nat.Prime 76753 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55299001441 : Nat.Prime 55299001441 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 5, 19, 79, 76753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr19, pr79, pr76753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item826318545493486907 : Extra.Classified 826318545493486907 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 83, 8573, 55299001441] ⟨pr3, pr7, pr83, pr8573, pr55299001441, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr36191 : Nat.Prime 36191 := 
  lucas 7 [2, 5, 7, 11, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8377 : Nat.Prime 8377 := by norm_num
theorem pr134033 : Nat.Prime 134033 := 
  lucas 3 [2, 2, 2, 2, 8377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8209 : Nat.Prime 8209 := by norm_num
theorem pr14217989 : Nat.Prime 14217989 := 
  lucas 2 [2, 2, 433, 8209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr433, pr8209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7622718878549 : Nat.Prime 7622718878549 := 
  lucas 2 [2, 2, 134033, 14217989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr134033, pr14217989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item827621456800701089 : Extra.Classified 827621456800701089 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 36191, 7622718878549] ⟨pr3, pr36191, pr7622718878549, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr27191 : Nat.Prime 27191 := 
  lucas 26 [2, 5, 2719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31613592656977 : Nat.Prime 31613592656977 := 
  lucas 5 [2, 2, 2, 2, 3, 11, 41, 43, 1249, 27191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr41, pr43, pr1249, pr27191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2845223339127931 : Nat.Prime 2845223339127931 := 
  lucas 3 [2, 3, 3, 5, 31613592656977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr31613592656977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item827959991686227929 : Extra.Classified 827959991686227929 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 97, 2845223339127931] ⟨pr3, pr97, pr2845223339127931, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr74929 : Nat.Prime 74929 := 
  lucas 17 [2, 2, 2, 2, 3, 7, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr42719 : Nat.Prime 42719 := 
  lucas 19 [2, 13, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85439 : Nat.Prime 85439 := 
  lucas 7 [2, 42719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr42719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1708781 : Nat.Prime 1708781 := 
  lucas 10 [2, 2, 5, 85439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr85439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr516051863 : Nat.Prime 516051863 := 
  lucas 5 [2, 151, 1708781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr1708781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1579118700781 : Nat.Prime 1579118700781 := 
  lucas 2 [2, 2, 3, 3, 5, 17, 516051863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr17, pr516051863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item828252495915740939 : Extra.Classified 828252495915740939 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 74929, 1579118700781] ⟨pr7, pr74929, pr1579118700781, trivial⟩ (by decide +kernel)⟩
theorem pr5801 : Nat.Prime 5801 := by norm_num
theorem pr22206229 : Nat.Prime 22206229 := 
  lucas 2 [2, 2, 3, 11, 29, 5801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr29, pr5801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145983749447 : Nat.Prime 145983749447 := 
  lucas 7 [2, 19, 173, 22206229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr173, pr22206229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2919674988941 : Nat.Prime 2919674988941 := 
  lucas 2 [2, 2, 5, 145983749447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr145983749447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr210216599203753 : Nat.Prime 210216599203753 := 
  lucas 10 [2, 2, 2, 3, 3, 2919674988941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr2919674988941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item829304483858805649 : Extra.Classified 829304483858805649 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 263, 210216599203753] ⟨pr3, pr5, pr263, pr210216599203753, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr91373 : Nat.Prime 91373 := 
  lucas 3 [2, 2, 53, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1595464866731 : Nat.Prime 1595464866731 := 
  lucas 6 [2, 5, 7, 43, 5801, 91373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr43, pr5801, pr91373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3190929733463 : Nat.Prime 3190929733463 := 
  lucas 5 [2, 1595464866731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1595464866731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1550791850463019 : Nat.Prime 1550791850463019 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 3190929733463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3190929733463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item829673639997715181 : Extra.Classified 829673639997715181 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 107, 1550791850463019] ⟨pr5, pr107, pr1550791850463019, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11321 : Nat.Prime 11321 := 
  lucas 3 [2, 2, 2, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67927 : Nat.Prime 67927 := 
  lucas 3 [2, 3, 11321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr21521 : Nat.Prime 21521 := 
  lucas 3 [2, 2, 2, 2, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172169 : Nat.Prime 172169 := 
  lucas 3 [2, 2, 2, 21521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr21521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item832033578070665983 : Extra.Classified 832033578070665983 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [61, 673, 1733, 67927, 172169] ⟨pr61, pr673, pr1733, pr67927, pr172169, trivial⟩ (by decide +kernel)⟩
theorem pr9931 : Nat.Prime 9931 := by norm_num
theorem pr2443027 : Nat.Prime 2443027 := 
  lucas 2 [2, 3, 41, 9931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr9931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr11197 : Nat.Prime 11197 := 
  lucas 2 [2, 2, 3, 3, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4810411136439427 : Nat.Prime 4810411136439427 := 
  lucas 2 [2, 3, 7, 53, 79, 11197, 2443027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr53, pr79, pr11197, pr2443027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item832201126604020903 : Extra.Classified 832201126604020903 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [173, 4810411136439427] ⟨pr173, pr4810411136439427, trivial⟩ (by decide +kernel)⟩
theorem pr7753 : Nat.Prime 7753 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr6949 : Nat.Prime 6949 := by norm_num
theorem pr127027721 : Nat.Prime 127027721 := 
  lucas 3 [2, 2, 2, 5, 457, 6949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr457, pr6949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item832406545044481423 : Extra.Classified 832406545044481423 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 19, 31, 41, 7753, 127027721] ⟨pr5, pr7, pr19, pr31, pr41, pr7753, pr127027721, trivial⟩ (by decide +kernel)⟩
theorem pr5557 : Nat.Prime 5557 := by norm_num
theorem pr6571 : Nat.Prime 6571 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr9962819 : Nat.Prime 9962819 := 
  lucas 2 [2, 23, 109, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr109, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item832721728441821509 : Extra.Classified 832721728441821509 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 109, 5557, 6571, 9962819] ⟨pr3, pr7, pr109, pr5557, pr6571, pr9962819, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr63691 : Nat.Prime 63691 := 
  lucas 15 [2, 3, 5, 11, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8599 : Nat.Prime 8599 := by norm_num
theorem pr292367 : Nat.Prime 292367 := 
  lucas 5 [2, 17, 8599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr8599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr8947031 : Nat.Prime 8947031 := 
  lucas 7 [2, 5, 229, 3907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr229, pr3907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item833019879294517567 : Extra.Classified 833019879294517567 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 63691, 292367, 8947031] ⟨pr5, pr63691, pr292367, pr8947031, trivial⟩ (by decide +kernel)⟩
theorem pr14411 : Nat.Prime 14411 := 
  lucas 2 [2, 5, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr979949 : Nat.Prime 979949 := 
  lucas 2 [2, 2, 17, 14411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr14411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr488014603 : Nat.Prime 488014603 := 
  lucas 14 [2, 3, 83, 979949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr979949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7808233649 : Nat.Prime 7808233649 := 
  lucas 3 [2, 2, 2, 2, 488014603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr488014603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15616467299 : Nat.Prime 15616467299 := 
  lucas 2 [2, 7808233649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7808233649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17802772720861 : Nat.Prime 17802772720861 := 
  lucas 2 [2, 2, 3, 5, 19, 15616467299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr15616467299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1246194090460271 : Nat.Prime 1246194090460271 := 
  lucas 7 [2, 5, 7, 17802772720861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr17802772720861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item833703846517921303 : Extra.Classified 833703846517921303 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [3, 223, 1246194090460271] ⟨pr3, pr223, pr1246194090460271, trivial⟩ (by decide +kernel)⟩
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr44029 : Nat.Prime 44029 := 
  lucas 6 [2, 2, 3, 3, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125218477 : Nat.Prime 125218477 := 
  lucas 5 [2, 2, 3, 3, 79, 44029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr79, pr44029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr500873909 : Nat.Prime 500873909 := 
  lucas 2 [2, 2, 125218477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr125218477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr1664645641 : Nat.Prime 1664645641 := 
  lucas 17 [2, 2, 2, 3, 5, 7, 7, 101, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr7, pr101, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item833777569307482717 : Extra.Classified 833777569307482717 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [500873909, 1664645641] ⟨pr500873909, pr1664645641, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr4454501 : Nat.Prime 4454501 := 
  lucas 3 [2, 2, 5, 5, 5, 59, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr59, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr21481 : Nat.Prime 21481 := 
  lucas 13 [2, 2, 2, 3, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr525513750807653 : Nat.Prime 525513750807653 := 
  lucas 2 [2, 2, 1373, 21481, 4454501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1373, pr21481, pr4454501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item835041350033360633 : Extra.Classified 835041350033360633 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 227, 525513750807653] ⟨pr7, pr227, pr525513750807653, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [819829776168067387, 820467320869969033, 820551085622559103, 821040645864753049, 821905401880425073, 821954949852155123, 822304573655299949, 823226541307327453, 824806883197664273, 825023267557447799, 826318545493486907, 827621456800701089, 827959991686227929, 828252495915740939, 829304483858805649, 829673639997715181, 832033578070665983, 832201126604020903, 832406545044481423, 832721728441821509, 833019879294517567, 833703846517921303, 833777569307482717, 835041350033360633]
theorem checked : Safe Extra.Classified entries :=
  cons item819829776168067387 (
  cons item820467320869969033 (
  cons item820551085622559103 (
  cons item821040645864753049 (
  cons item821905401880425073 (
  cons item821954949852155123 (
  cons item822304573655299949 (
  cons item823226541307327453 (
  cons item824806883197664273 (
  cons item825023267557447799 (
  cons item826318545493486907 (
  cons item827621456800701089 (
  cons item827959991686227929 (
  cons item828252495915740939 (
  cons item829304483858805649 (
  cons item829673639997715181 (
  cons item832033578070665983 (
  cons item832201126604020903 (
  cons item832406545044481423 (
  cons item832721728441821509 (
  cons item833019879294517567 (
  cons item833703846517921303 (
  cons item833777569307482717 (
  cons item835041350033360633 (nil))))))))))))))))))))))))
end Sieve.Check15b40
