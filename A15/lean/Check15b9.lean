import Extra
namespace Sieve.Check15b9
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr73421 : Nat.Prime 73421 := 
  lucas 2 [2, 2, 5, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr146843 : Nat.Prime 146843 := 
  lucas 2 [2, 73421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr55333 : Nat.Prime 55333 := 
  lucas 6 [2, 2, 3, 3, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2323987 : Nat.Prime 2323987 := 
  lucas 3 [2, 3, 7, 55333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr55333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr3499924423 : Nat.Prime 3499924423 := 
  lucas 3 [2, 3, 251, 2323987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr251, pr2323987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16446060865490849 : Nat.Prime 16446060865490849 := 
  lucas 3 [2, 2, 2, 2, 2, 146843, 3499924423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr146843, pr3499924423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item345367278175308853 : Extra.Classified 345367278175308853 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 16446060865490849] ⟨pr3, pr7, pr16446060865490849, trivial⟩ (by decide +kernel)⟩
theorem pr7481 : Nat.Prime 7481 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr70621 : Nat.Prime 70621 := 
  lucas 6 [2, 2, 3, 5, 11, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr124567 : Nat.Prime 124567 := 
  lucas 3 [2, 3, 13, 1597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653727617 : Nat.Prime 653727617 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 41, 124567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr41, pr124567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item345374564238414533 : Extra.Classified 345374564238414533 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7481, 70621, 653727617] ⟨pr7481, pr70621, pr653727617, trivial⟩ (by decide +kernel)⟩
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr10937 : Nat.Prime 10937 := 
  lucas 3 [2, 2, 2, 1367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22180237 : Nat.Prime 22180237 := 
  lucas 2 [2, 2, 3, 13, 13, 10937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr10937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1730058487 : Nat.Prime 1730058487 := 
  lucas 3 [2, 3, 13, 22180237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr22180237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr554959 : Nat.Prime 554959 := 
  lucas 3 [2, 3, 3, 3, 43, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr43, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34564015003933189 : Nat.Prime 34564015003933189 := 
  lucas 2 [2, 2, 3, 3, 554959, 1730058487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr554959, pr1730058487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr345640150039331891 : Nat.Prime 345640150039331891 := 
  lucas 2 [2, 5, 34564015003933189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr34564015003933189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item345640150039340083 : Extra.Classified 345640150039340083 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [345640150039331891] ⟨pr345640150039331891, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr224027 : Nat.Prime 224027 := 
  lucas 2 [2, 11, 17, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1344163 : Nat.Prime 1344163 := 
  lucas 2 [2, 3, 224027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr224027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr253823 : Nat.Prime 253823 := 
  lucas 5 [2, 179, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr257471451803 : Nat.Prime 257471451803 := 
  lucas 2 [2, 277, 1831, 253823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr277, pr1831, pr253823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item346083599069877937 : Extra.Classified 346083599069877937 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1344163, 257471451803] ⟨pr1344163, pr257471451803, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr103123 : Nat.Prime 103123 := 
  lucas 3 [2, 3, 3, 17, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr412493 : Nat.Prime 412493 := 
  lucas 2 [2, 2, 103123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr103123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr32573 : Nat.Prime 32573 := 
  lucas 2 [2, 2, 17, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16677377 : Nat.Prime 16677377 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 32573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr32573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item346393456891668029 : Extra.Classified 346393456891668029 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [43, 1171, 412493, 16677377] ⟨pr43, pr1171, pr412493, pr16677377, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr11317 : Nat.Prime 11317 := 
  lucas 2 [2, 2, 3, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr148471 : Nat.Prime 148471 := 
  lucas 3 [2, 3, 5, 7, 7, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40325911369 : Nat.Prime 40325911369 := 
  lucas 11 [2, 2, 2, 3, 11317, 148471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11317, pr148471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item346737388819248121 : Extra.Classified 346737388819248121 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 61, 4547, 40325911369] ⟨pr31, pr61, pr4547, pr40325911369, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr43321 : Nat.Prime 43321 := 
  lucas 13 [2, 2, 2, 3, 5, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20407 : Nat.Prime 20407 := 
  lucas 5 [2, 3, 19, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81629 : Nat.Prime 81629 := 
  lucas 2 [2, 2, 20407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr20407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr12511 : Nat.Prime 12511 := 
  lucas 3 [2, 3, 3, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200177 : Nat.Prime 200177 := 
  lucas 3 [2, 2, 2, 2, 12511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr12511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2802479 : Nat.Prime 2802479 := 
  lucas 7 [2, 7, 200177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr200177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item346859313805354387 : Extra.Classified 346859313805354387 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 43321, 81629, 2802479] ⟨pr5, pr7, pr43321, pr81629, pr2802479, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr265847 : Nat.Prime 265847 := 
  lucas 5 [2, 7, 17, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr10567 : Nat.Prime 10567 := 
  lucas 6 [2, 3, 3, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr123697303 : Nat.Prime 123697303 := 
  lucas 3 [2, 3, 1951, 10567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1951, pr10567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62343440713 : Nat.Prime 62343440713 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 123697303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr123697303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item348050150347809179 : Extra.Classified 348050150347809179 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 265847, 62343440713] ⟨pr3, pr7, pr265847, pr62343440713, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr22621 : Nat.Prime 22621 := 
  lucas 2 [2, 2, 3, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2302998769 : Nat.Prime 2302998769 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 7, 101, 22621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr101, pr22621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item348761972058584449 : Extra.Classified 348761972058584449 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 31, 113, 2543, 2302998769] ⟨pr17, pr31, pr113, pr2543, pr2302998769, trivial⟩ (by decide +kernel)⟩
theorem pr6373 : Nat.Prime 6373 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr74831767 : Nat.Prime 74831767 := 
  lucas 5 [2, 3, 19, 103, 6373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr103, pr6373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr62207 : Nat.Prime 62207 := 
  lucas 5 [2, 19, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274332871 : Nat.Prime 274332871 := 
  lucas 3 [2, 3, 3, 5, 7, 7, 62207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr7, pr62207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item348989829212921971 : Extra.Classified 348989829212921971 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [17, 74831767, 274332871] ⟨pr17, pr74831767, pr274332871, trivial⟩ (by decide +kernel)⟩
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr89725297 : Nat.Prime 89725297 := 
  lucas 5 [2, 2, 2, 2, 3, 19, 37, 2659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr37, pr2659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr538351783 : Nat.Prime 538351783 := 
  lucas 3 [2, 3, 89725297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89725297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr796699 : Nat.Prime 796699 := 
  lucas 2 [2, 3, 3, 7, 6323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr6323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr648512987 : Nat.Prime 648512987 := 
  lucas 2 [2, 11, 37, 796699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr37, pr796699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item349128122850105853 : Extra.Classified 349128122850105853 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [538351783, 648512987] ⟨pr538351783, pr648512987, trivial⟩ (by decide +kernel)⟩
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr10714961 : Nat.Prime 10714961 := 
  lucas 3 [2, 2, 2, 2, 5, 151, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr151, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr1291281380033 : Nat.Prime 1291281380033 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 269, 10714961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr269, pr10714961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27061 : Nat.Prime 27061 := 
  lucas 2 [2, 2, 3, 5, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69886730850146027 : Nat.Prime 69886730850146027 := 
  lucas 2 [2, 27061, 1291281380033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27061, pr1291281380033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item349433654250731159 : Extra.Classified 349433654250731159 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 69886730850146027] ⟨pr5, pr69886730850146027, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr128939 : Nat.Prime 128939 := 
  lucas 2 [2, 23, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1124348081 : Nat.Prime 1124348081 := 
  lucas 6 [2, 2, 2, 2, 5, 109, 128939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr109, pr128939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr182144389123 : Nat.Prime 182144389123 := 
  lucas 2 [2, 3, 3, 3, 3, 1124348081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr1124348081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr21323 : Nat.Prime 21323 := 
  lucas 5 [2, 7, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69909566566855123 : Nat.Prime 69909566566855123 := 
  lucas 3 [2, 3, 3, 21323, 182144389123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr21323, pr182144389123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item349547832834275623 : Extra.Classified 349547832834275623 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 69909566566855123] ⟨pr5, pr69909566566855123, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr3637 : Nat.Prime 3637 := by norm_num
theorem pr7684391807 : Nat.Prime 7684391807 := 
  lucas 5 [2, 7, 13, 13, 19, 47, 3637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr13, pr19, pr47, pr3637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item349985540321507171 : Extra.Classified 349985540321507171 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 113, 1129, 7684391807] ⟨pr3, pr7, pr17, pr113, pr1129, pr7684391807, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr50707 : Nat.Prime 50707 := 
  lucas 3 [2, 3, 3, 3, 3, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr912727 : Nat.Prime 912727 := 
  lucas 3 [2, 3, 3, 50707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr50707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82145431 : Nat.Prime 82145431 := 
  lucas 22 [2, 3, 3, 5, 912727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr912727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item350084178145634003 : Extra.Classified 350084178145634003 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 31, 73, 223, 563, 82145431] ⟨pr3, pr5, pr31, pr73, pr223, pr563, pr82145431, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr1133677 : Nat.Prime 1133677 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12301 : Nat.Prime 12301 := 
  lucas 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147613 : Nat.Prime 147613 := 
  lucas 2 [2, 2, 3, 12301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr12301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9447233 : Nat.Prime 9447233 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 147613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr147613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item351045300568692773 : Extra.Classified 351045300568692773 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [73, 449, 1133677, 9447233] ⟨pr73, pr449, pr1133677, pr9447233, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr19403 : Nat.Prime 19403 := 
  lucas 2 [2, 89, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr32983 : Nat.Prime 32983 := 
  lucas 3 [2, 3, 23, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6590402296403 : Nat.Prime 6590402296403 := 
  lucas 2 [2, 19, 271, 19403, 32983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr271, pr19403, pr32983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50179323084812443 : Nat.Prime 50179323084812443 := 
  lucas 2 [2, 3, 3, 3, 3, 47, 6590402296403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr47, pr6590402296403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item351255261593687357 : Extra.Classified 351255261593687357 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 50179323084812443] ⟨pr7, pr50179323084812443, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr35899 : Nat.Prime 35899 := 
  lucas 2 [2, 3, 31, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr128659 : Nat.Prime 128659 := 
  lucas 11 [2, 3, 41, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27430613437 : Nat.Prime 27430613437 := 
  lucas 2 [2, 2, 3, 109, 163, 128659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr109, pr163, pr128659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item351549178263626107 : Extra.Classified 351549178263626107 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 35899, 27430613437] ⟨pr3, pr7, pr17, pr35899, pr27430613437, trivial⟩ (by decide +kernel)⟩
theorem pr2333081 : Nat.Prime 2333081 := 
  lucas 12 [2, 2, 2, 5, 17, 47, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr47, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7919 : Nat.Prime 7919 := by norm_num
theorem pr63353 : Nat.Prime 63353 := 
  lucas 3 [2, 2, 2, 7919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr23833 : Nat.Prime 23833 := 
  lucas 5 [2, 2, 2, 3, 3, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr238331 : Nat.Prime 238331 := 
  lucas 6 [2, 5, 23833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150989838431 : Nat.Prime 150989838431 := 
  lucas 17 [2, 5, 63353, 238331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr63353, pr238331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item352271523236440007 : Extra.Classified 352271523236440007 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [2333081, 150989838431] ⟨pr2333081, pr150989838431, trivial⟩ (by decide +kernel)⟩
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr433649269 : Nat.Prime 433649269 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 13, 23, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr13, pr23, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179530797367 : Nat.Prime 179530797367 := 
  lucas 3 [2, 3, 3, 23, 433649269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr433649269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5385923921011 : Nat.Prime 5385923921011 := 
  lucas 3 [2, 3, 5, 179530797367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr179530797367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item352794174597984557 : Extra.Classified 352794174597984557 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 2113, 5385923921011] ⟨pr31, pr2113, pr5385923921011, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr7211 : Nat.Prime 7211 := by norm_num
theorem pr210676577 : Nat.Prime 210676577 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 83, 7211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr83, pr7211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr532313 : Nat.Prime 532313 := 
  lucas 5 [2, 2, 2, 11, 23, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr23, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1674656699 : Nat.Prime 1674656699 := 
  lucas 2 [2, 11, 11, 13, 532313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr13, pr532313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item352810940995439579 : Extra.Classified 352810940995439579 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [210676577, 1674656699] ⟨pr210676577, pr1674656699, trivial⟩ (by decide +kernel)⟩
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr8384419 : Nat.Prime 8384419 := 
  lucas 3 [2, 3, 3, 3, 7, 41, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr41, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9155785549 : Nat.Prime 9155785549 := 
  lucas 10 [2, 2, 3, 7, 13, 8384419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr8384419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr2143459 : Nat.Prime 2143459 := 
  lucas 2 [2, 3, 3, 193, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr193, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117750305622443947 : Nat.Prime 117750305622443947 := 
  lucas 2 [2, 3, 2143459, 9155785549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2143459, pr9155785549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item353250916867335937 : Extra.Classified 353250916867335937 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 117750305622443947] ⟨pr3, pr117750305622443947, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11887 : Nat.Prime 11887 := 
  lucas 3 [2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6163 : Nat.Prime 6163 := by norm_num
theorem pr36979 : Nat.Prime 36979 := 
  lucas 3 [2, 3, 6163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46663 : Nat.Prime 46663 := 
  lucas 5 [2, 3, 7, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item353353775112154937 : Extra.Classified 353353775112154937 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 23, 107, 11887, 36979, 46663] ⟨pr7, pr23, pr107, pr11887, pr36979, pr46663, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr150909529 : Nat.Prime 150909529 := 
  lucas 53 [2, 2, 2, 3, 7, 11, 127, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr127, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr603638117 : Nat.Prime 603638117 := 
  lucas 2 [2, 2, 150909529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr150909529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr52914917336221 : Nat.Prime 52914917336221 := 
  lucas 2 [2, 2, 3, 3, 5, 487, 603638117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr487, pr603638117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117788605990427947 : Nat.Prime 117788605990427947 := 
  lucas 7 [2, 3, 7, 53, 52914917336221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr53, pr52914917336221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item353365817971283849 : Extra.Classified 353365817971283849 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 117788605990427947] ⟨pr3, pr117788605990427947, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [345367278175308853, 345374564238414533, 345640150039340083, 346083599069877937, 346393456891668029, 346737388819248121, 346859313805354387, 348050150347809179, 348761972058584449, 348989829212921971, 349128122850105853, 349433654250731159, 349547832834275623, 349985540321507171, 350084178145634003, 351045300568692773, 351255261593687357, 351549178263626107, 352271523236440007, 352794174597984557, 352810940995439579, 353250916867335937, 353353775112154937, 353365817971283849]
theorem checked : Safe Extra.Classified entries :=
  cons item345367278175308853 (
  cons item345374564238414533 (
  cons item345640150039340083 (
  cons item346083599069877937 (
  cons item346393456891668029 (
  cons item346737388819248121 (
  cons item346859313805354387 (
  cons item348050150347809179 (
  cons item348761972058584449 (
  cons item348989829212921971 (
  cons item349128122850105853 (
  cons item349433654250731159 (
  cons item349547832834275623 (
  cons item349985540321507171 (
  cons item350084178145634003 (
  cons item351045300568692773 (
  cons item351255261593687357 (
  cons item351549178263626107 (
  cons item352271523236440007 (
  cons item352794174597984557 (
  cons item352810940995439579 (
  cons item353250916867335937 (
  cons item353353775112154937 (
  cons item353365817971283849 (nil))))))))))))))))))))))))
end Sieve.Check15b9
