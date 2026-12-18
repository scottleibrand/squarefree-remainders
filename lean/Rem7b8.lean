import Basic
namespace Sieve.Rem7b8
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item26828977408286551 : PrimeCert.Good 11 26828977408286551 :=
  composite 53 (by decide +kernel)
theorem item26834026792304239 : PrimeCert.Good 11 26834026792304239 :=
  composite 79 (by decide +kernel)
theorem item26846516587527151 : PrimeCert.Good 11 26846516587527151 :=
  composite 53 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr5670649 : Nat.Prime 5670649 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 3, 3, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13553 : Nat.Prime 13553 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27107 : Nat.Prime 27107 := 
  lucas 2 [2, 13553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr225801311 : Nat.Prime 225801311 := 
  lucas 7 [2, 5, 7, 7, 17, 27107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr17, pr27107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26889239546837683 : PrimeCert.Good 11 26889239546837683 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 5670649, 225801311] ⟨pr3, pr7, pr5670649, pr225801311, trivial⟩ (by decide +kernel)⟩
theorem item26896681661491303 : PrimeCert.Good 11 26896681661491303 :=
  composite 191 (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr345773 : Nat.Prime 345773 := 
  lucas 2 [2, 2, 7, 53, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr53, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr224201 : Nat.Prime 224201 := 
  lucas 3 [2, 2, 2, 5, 5, 19, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr19, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1345207 : Nat.Prime 1345207 := 
  lucas 3 [2, 3, 224201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr224201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26924412410736739 : PrimeCert.Good 11 26924412410736739 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 17, 227, 345773, 1345207] ⟨pr3, pr5, pr17, pr227, pr345773, pr1345207, trivial⟩ (by decide +kernel)⟩
theorem item27001508541198307 : PrimeCert.Good 11 27001508541198307 :=
  composite 571 (by decide +kernel)
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr4889 : Nat.Prime 4889 := by norm_num
theorem pr39113 : Nat.Prime 39113 := 
  lucas 3 [2, 2, 2, 4889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr1363751 : Nat.Prime 1363751 := 
  lucas 7 [2, 5, 5, 5, 5, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51822539 : Nat.Prime 51822539 := 
  lucas 2 [2, 19, 1363751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1363751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27010935382328683 : PrimeCert.Good 11 27010935382328683 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 2221, 39113, 51822539] ⟨pr2, pr3, pr2221, pr39113, pr51822539, trivial⟩ (by decide +kernel)⟩
theorem item27016961937201583 : PrimeCert.Good 11 27016961937201583 :=
  composite 79 (by decide +kernel)
theorem item27021693299256583 : PrimeCert.Good 11 27021693299256583 :=
  composite 1667 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr48647 : Nat.Prime 48647 := 
  lucas 5 [2, 13, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3210703 : Nat.Prime 3210703 := 
  lucas 3 [2, 3, 11, 48647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr48647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr7788853 : Nat.Prime 7788853 := 
  lucas 2 [2, 2, 3, 3, 3, 41, 1759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr41, pr1759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27133347657620527 : PrimeCert.Good 11 27133347657620527 :=
  fun _ => ⟨9, by decide, by decide, success [5, 7, 31, 3210703, 7788853] ⟨pr5, pr7, pr31, pr3210703, pr7788853, trivial⟩ (by decide +kernel)⟩
theorem item27227061337122187 : PrimeCert.Good 11 27227061337122187 :=
  composite 326087 (by decide +kernel)
theorem item27242407623992983 : PrimeCert.Good 11 27242407623992983 :=
  composite 7951 (by decide +kernel)
theorem item27257519476952503 : PrimeCert.Good 11 27257519476952503 :=
  composite 151 (by decide +kernel)
theorem item27317533734348883 : PrimeCert.Good 11 27317533734348883 :=
  composite 50971 (by decide +kernel)
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr73379 : Nat.Prime 73379 := 
  lucas 2 [2, 19, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587033 : Nat.Prime 587033 := 
  lucas 3 [2, 2, 2, 73379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr73379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3522199 : Nat.Prime 3522199 := 
  lucas 3 [2, 3, 587033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr587033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr43913281 : Nat.Prime 43913281 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 3, 5, 149, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr149, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27376822653210727 : PrimeCert.Good 11 27376822653210727 :=
  fun _ => ⟨6, by decide, by decide, success [3, 59, 3522199, 43913281] ⟨pr3, pr59, pr3522199, pr43913281, trivial⟩ (by decide +kernel)⟩
theorem item27428474353091407 : PrimeCert.Good 11 27428474353091407 :=
  composite 79 (by decide +kernel)
theorem item27466171577760787 : PrimeCert.Good 11 27466171577760787 :=
  composite 31 (by decide +kernel)
theorem item27473008150357207 : PrimeCert.Good 11 27473008150357207 :=
  composite 14723 (by decide +kernel)
theorem item27516553956400867 : PrimeCert.Good 11 27516553956400867 :=
  composite 71 (by decide +kernel)
theorem item27532692855521179 : PrimeCert.Good 11 27532692855521179 :=
  composite 10531 (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr4999 : Nat.Prime 4999 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr2389523 : Nat.Prime 2389523 := 
  lucas 2 [2, 239, 4999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr4999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22207653276481 : Nat.Prime 22207653276481 := 
  lucas 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 461, 2389523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr461, pr2389523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr888306131059241 : Nat.Prime 888306131059241 := 
  lucas 3 [2, 2, 2, 5, 22207653276481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr22207653276481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27537490062836503 : PrimeCert.Good 11 27537490062836503 :=
  fun _ => ⟨5, by decide, by decide, success [31, 888306131059241] ⟨pr31, pr888306131059241, trivial⟩ (by decide +kernel)⟩
theorem item27596713049353051 : PrimeCert.Good 11 27596713049353051 :=
  composite 97 (by decide +kernel)
theorem item27614947714942183 : PrimeCert.Good 11 27614947714942183 :=
  composite 919 (by decide +kernel)
theorem item27705114467214451 : PrimeCert.Good 11 27705114467214451 :=
  composite 53 (by decide +kernel)
theorem item27771756766167751 : PrimeCert.Good 11 27771756766167751 :=
  composite 24827863 (by decide +kernel)
theorem item27853763043210451 : PrimeCert.Good 11 27853763043210451 :=
  composite 271 (by decide +kernel)
theorem item27859410212549731 : PrimeCert.Good 11 27859410212549731 :=
  composite 229 (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr8819 : Nat.Prime 8819 := by norm_num
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr100643624032781 : Nat.Prime 100643624032781 := 
  lucas 3 [2, 2, 5, 137, 1949, 2137, 8819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr137, pr1949, pr2137, pr8819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27878283857080339 : PrimeCert.Good 11 27878283857080339 :=
  fun _ => ⟨1, by decide, by decide, success [277, 100643624032781] ⟨pr277, pr100643624032781, trivial⟩ (by decide +kernel)⟩
theorem item27901346718834727 : PrimeCert.Good 11 27901346718834727 :=
  composite 1163 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr229223 : Nat.Prime 229223 := 
  lucas 5 [2, 7, 7, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr91573 : Nat.Prime 91573 := 
  lucas 5 [2, 2, 3, 13, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr228016771 : Nat.Prime 228016771 := 
  lucas 3 [2, 3, 5, 83, 91573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr83, pr91573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27962678239929187 : PrimeCert.Good 11 27962678239929187 :=
  fun _ => ⟨5, by decide, by decide, success [5, 107, 229223, 228016771] ⟨pr5, pr107, pr229223, pr228016771, trivial⟩ (by decide +kernel)⟩
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr7422083 : Nat.Prime 7422083 := 
  lucas 2 [2, 31, 59, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr59, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8429 : Nat.Prime 8429 := by norm_num
theorem pr250242950429 : Nat.Prime 250242950429 := 
  lucas 2 [2, 2, 8429, 7422083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8429, pr7422083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr187682212821751 : Nat.Prime 187682212821751 := 
  lucas 3 [2, 3, 5, 5, 5, 250242950429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr250242950429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item27964649710440907 : PrimeCert.Good 11 27964649710440907 :=
  fun _ => ⟨3, by decide, by decide, success [149, 187682212821751] ⟨pr149, pr187682212821751, trivial⟩ (by decide +kernel)⟩
theorem pr6659 : Nat.Prime 6659 := by norm_num
theorem pr1118713 : Nat.Prime 1118713 := 
  lucas 10 [2, 2, 2, 3, 7, 6659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr6659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr530269963 : Nat.Prime 530269963 := 
  lucas 2 [2, 3, 79, 1118713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr1118713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4666678988818837 : Nat.Prime 4666678988818837 := 
  lucas 5 [2, 2, 3, 11, 11, 11, 19, 29, 530269963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr11, pr19, pr29, pr530269963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28000073932913023 : PrimeCert.Good 11 28000073932913023 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 4666678988818837] ⟨pr2, pr3, pr4666678988818837, trivial⟩ (by decide +kernel)⟩
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr4051 : Nat.Prime 4051 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr168651233 : Nat.Prime 168651233 := 
  lucas 3 [2, 2, 2, 2, 2, 1301, 4051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1301, pr4051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr3041119033457 : Nat.Prime 3041119033457 := 
  lucas 3 [2, 2, 2, 2, 7, 7, 23, 168651233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr7, pr23, pr168651233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28084734273975523 : PrimeCert.Good 11 28084734273975523 :=
  fun _ => ⟨7, by decide, by decide, success [5, 1847, 3041119033457] ⟨pr5, pr1847, pr3041119033457, trivial⟩ (by decide +kernel)⟩
theorem item28231090398160927 : PrimeCert.Good 11 28231090398160927 :=
  composite 617 (by decide +kernel)
theorem item28258477000904851 : PrimeCert.Good 11 28258477000904851 :=
  composite 17 (by decide +kernel)
theorem item28288345446658879 : PrimeCert.Good 11 28288345446658879 :=
  composite 86263 (by decide +kernel)
theorem item28323870278452603 : PrimeCert.Good 11 28323870278452603 :=
  composite 29 (by decide +kernel)
theorem item28334876632578583 : PrimeCert.Good 11 28334876632578583 :=
  composite 29 (by decide +kernel)
theorem item28372946887937527 : PrimeCert.Good 11 28372946887937527 :=
  composite 17 (by decide +kernel)
theorem item28477792582720279 : PrimeCert.Good 11 28477792582720279 :=
  composite 59 (by decide +kernel)
theorem item28506353181050851 : PrimeCert.Good 11 28506353181050851 :=
  composite 277 (by decide +kernel)
theorem item28522765366750411 : PrimeCert.Good 11 28522765366750411 :=
  composite 71 (by decide +kernel)
theorem item28529241017059339 : PrimeCert.Good 11 28529241017059339 :=
  composite 113 (by decide +kernel)
theorem item28532485876070887 : PrimeCert.Good 11 28532485876070887 :=
  composite 26426707 (by decide +kernel)
theorem item28558261425671503 : PrimeCert.Good 11 28558261425671503 :=
  composite 131 (by decide +kernel)
theorem item28570319950718779 : PrimeCert.Good 11 28570319950718779 :=
  composite 43 (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr8233 : Nat.Prime 8233 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr550117 : Nat.Prime 550117 := 
  lucas 2 [2, 2, 3, 3, 7, 37, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr37, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28613497324981003 : PrimeCert.Good 11 28613497324981003 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 359, 419, 8233, 550117] ⟨pr2, pr3, pr7, pr359, pr419, pr8233, pr550117, trivial⟩ (by decide +kernel)⟩
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr575077 : Nat.Prime 575077 := 
  lucas 2 [2, 2, 3, 17, 2819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr2819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr224897 : Nat.Prime 224897 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8096293 : Nat.Prime 8096293 := 
  lucas 2 [2, 2, 3, 3, 224897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr224897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2380310143 : Nat.Prime 2380310143 := 
  lucas 3 [2, 3, 7, 7, 8096293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr8096293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item28746093938226487 : PrimeCert.Good 11 28746093938226487 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 575077, 2380310143] ⟨pr3, pr7, pr575077, pr2380310143, trivial⟩ (by decide +kernel)⟩
theorem item28774891355541307 : PrimeCert.Good 11 28774891355541307 :=
  composite 15587519 (by decide +kernel)
theorem item28884412471302907 : PrimeCert.Good 11 28884412471302907 :=
  composite 701 (by decide +kernel)
theorem item28911433877940931 : PrimeCert.Good 11 28911433877940931 :=
  composite 11383 (by decide +kernel)
theorem item29030047338972103 : PrimeCert.Good 11 29030047338972103 :=
  composite 191 (by decide +kernel)
theorem item29107897981877527 : PrimeCert.Good 11 29107897981877527 :=
  composite 19 (by decide +kernel)
theorem item29258528552826451 : PrimeCert.Good 11 29258528552826451 :=
  composite 173 (by decide +kernel)
theorem item29262488632124227 : PrimeCert.Good 11 29262488632124227 :=
  composite 223 (by decide +kernel)
theorem item29439568505489839 : PrimeCert.Good 11 29439568505489839 :=
  composite 421 (by decide +kernel)
theorem item29491660124202931 : PrimeCert.Good 11 29491660124202931 :=
  composite 2593 (by decide +kernel)
theorem item29502904008193387 : PrimeCert.Good 11 29502904008193387 :=
  composite 181 (by decide +kernel)
theorem item29543369082712783 : PrimeCert.Good 11 29543369082712783 :=
  composite 19489 (by decide +kernel)
theorem item29560125114063223 : PrimeCert.Good 11 29560125114063223 :=
  composite 61 (by decide +kernel)
theorem item29585942004244579 : PrimeCert.Good 11 29585942004244579 :=
  composite 23 (by decide +kernel)
theorem item29618813110135939 : PrimeCert.Good 11 29618813110135939 :=
  composite 4289 (by decide +kernel)
theorem item29690315849751523 : PrimeCert.Good 11 29690315849751523 :=
  composite 31 (by decide +kernel)
theorem item29741440499726551 : PrimeCert.Good 11 29741440499726551 :=
  composite 40693 (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr1675771 : Nat.Prime 1675771 := 
  lucas 11 [2, 3, 5, 83, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr83, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr40897 : Nat.Prime 40897 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224688119 : Nat.Prime 224688119 := 
  lucas 13 [2, 41, 67, 40897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr67, pr40897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item29745540875315203 : PrimeCert.Good 11 29745540875315203 :=
  fun _ => ⟨5, by decide, by decide, success [79, 1675771, 224688119] ⟨pr79, pr1675771, pr224688119, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [26828977408286551, 26834026792304239, 26846516587527151, 26889239546837683, 26896681661491303, 26924412410736739, 27001508541198307, 27010935382328683, 27016961937201583, 27021693299256583, 27133347657620527, 27227061337122187, 27242407623992983, 27257519476952503, 27317533734348883, 27376822653210727, 27428474353091407, 27466171577760787, 27473008150357207, 27516553956400867, 27532692855521179, 27537490062836503, 27596713049353051, 27614947714942183, 27705114467214451, 27771756766167751, 27853763043210451, 27859410212549731, 27878283857080339, 27901346718834727, 27962678239929187, 27964649710440907, 28000073932913023, 28084734273975523, 28231090398160927, 28258477000904851, 28288345446658879, 28323870278452603, 28334876632578583, 28372946887937527, 28477792582720279, 28506353181050851, 28522765366750411, 28529241017059339, 28532485876070887, 28558261425671503, 28570319950718779, 28613497324981003, 28746093938226487, 28774891355541307, 28884412471302907, 28911433877940931, 29030047338972103, 29107897981877527, 29258528552826451, 29262488632124227, 29439568505489839, 29491660124202931, 29502904008193387, 29543369082712783, 29560125114063223, 29585942004244579, 29618813110135939, 29690315849751523, 29741440499726551, 29745540875315203]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item26828977408286551 (
  cons item26834026792304239 (
  cons item26846516587527151 (
  cons item26889239546837683 (
  cons item26896681661491303 (
  cons item26924412410736739 (
  cons item27001508541198307 (
  cons item27010935382328683 (
  cons item27016961937201583 (
  cons item27021693299256583 (
  cons item27133347657620527 (
  cons item27227061337122187 (
  cons item27242407623992983 (
  cons item27257519476952503 (
  cons item27317533734348883 (
  cons item27376822653210727 (
  cons item27428474353091407 (
  cons item27466171577760787 (
  cons item27473008150357207 (
  cons item27516553956400867 (
  cons item27532692855521179 (
  cons item27537490062836503 (
  cons item27596713049353051 (
  cons item27614947714942183 (
  cons item27705114467214451 (
  cons item27771756766167751 (
  cons item27853763043210451 (
  cons item27859410212549731 (
  cons item27878283857080339 (
  cons item27901346718834727 (
  cons item27962678239929187 (
  cons item27964649710440907 (
  cons item28000073932913023 (
  cons item28084734273975523 (
  cons item28231090398160927 (
  cons item28258477000904851 (
  cons item28288345446658879 (
  cons item28323870278452603 (
  cons item28334876632578583 (
  cons item28372946887937527 (
  cons item28477792582720279 (
  cons item28506353181050851 (
  cons item28522765366750411 (
  cons item28529241017059339 (
  cons item28532485876070887 (
  cons item28558261425671503 (
  cons item28570319950718779 (
  cons item28613497324981003 (
  cons item28746093938226487 (
  cons item28774891355541307 (
  cons item28884412471302907 (
  cons item28911433877940931 (
  cons item29030047338972103 (
  cons item29107897981877527 (
  cons item29258528552826451 (
  cons item29262488632124227 (
  cons item29439568505489839 (
  cons item29491660124202931 (
  cons item29502904008193387 (
  cons item29543369082712783 (
  cons item29560125114063223 (
  cons item29585942004244579 (
  cons item29618813110135939 (
  cons item29690315849751523 (
  cons item29741440499726551 (
  cons item29745540875315203 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b8
