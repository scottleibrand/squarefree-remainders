import Basic
namespace Sieve.Rem7b26
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr303703 : Nat.Prime 303703 := 
  lucas 5 [2, 3, 7, 7, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3644437 : Nat.Prime 3644437 := 
  lucas 2 [2, 2, 3, 303703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr303703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2939 : Nat.Prime 2939 := by norm_num
theorem pr94049 : Nat.Prime 94049 := 
  lucas 3 [2, 2, 2, 2, 2, 2939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10721587 : Nat.Prime 10721587 := 
  lucas 3 [2, 3, 19, 94049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr94049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr364533959 : Nat.Prime 364533959 := 
  lucas 11 [2, 17, 10721587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr10721587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2657042095872167 : Nat.Prime 2657042095872167 := 
  lucas 5 [2, 3644437, 364533959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3644437, pr364533959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item82368304972037179 : PrimeCert.Good 11 82368304972037179 :=
  fun _ => ⟨1, by decide, by decide, success [31, 2657042095872167] ⟨pr31, pr2657042095872167, trivial⟩ (by decide +kernel)⟩
theorem item82373282621709703 : PrimeCert.Good 11 82373282621709703 :=
  composite 13 (by decide +kernel)
theorem item82393996467507523 : PrimeCert.Good 11 82393996467507523 :=
  composite 19 (by decide +kernel)
theorem item82434055974569503 : PrimeCert.Good 11 82434055974569503 :=
  composite 103 (by decide +kernel)
theorem item82439210937097123 : PrimeCert.Good 11 82439210937097123 :=
  composite 29389 (by decide +kernel)
theorem item82462428208563883 : PrimeCert.Good 11 82462428208563883 :=
  composite 39839 (by decide +kernel)
theorem item82479049944320527 : PrimeCert.Good 11 82479049944320527 :=
  composite 1609 (by decide +kernel)
theorem item82483388592425503 : PrimeCert.Good 11 82483388592425503 :=
  composite 17 (by decide +kernel)
theorem item82511048853807127 : PrimeCert.Good 11 82511048853807127 :=
  composite 29 (by decide +kernel)
theorem item82517460351975079 : PrimeCert.Good 11 82517460351975079 :=
  composite 557 (by decide +kernel)
theorem item82710709581110587 : PrimeCert.Good 11 82710709581110587 :=
  composite 31 (by decide +kernel)
theorem item82785216312016639 : PrimeCert.Good 11 82785216312016639 :=
  composite 47 (by decide +kernel)
theorem item82885458181205023 : PrimeCert.Good 11 82885458181205023 :=
  composite 2909 (by decide +kernel)
theorem item82999422911487139 : PrimeCert.Good 11 82999422911487139 :=
  composite 1153 (by decide +kernel)
theorem item83037363091062739 : PrimeCert.Good 11 83037363091062739 :=
  composite 67 (by decide +kernel)
theorem item83068571672508283 : PrimeCert.Good 11 83068571672508283 :=
  composite 97919 (by decide +kernel)
theorem item83164737576479479 : PrimeCert.Good 11 83164737576479479 :=
  composite 74903 (by decide +kernel)
theorem item83186796824714851 : PrimeCert.Good 11 83186796824714851 :=
  composite 135483587 (by decide +kernel)
theorem item83210530011334387 : PrimeCert.Good 11 83210530011334387 :=
  composite 8243 (by decide +kernel)
theorem item83323090411329679 : PrimeCert.Good 11 83323090411329679 :=
  composite 53 (by decide +kernel)
theorem item83346760027368727 : PrimeCert.Good 11 83346760027368727 :=
  composite 8563817 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3851 : Nat.Prime 3851 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr47056513883 : Nat.Prime 47056513883 := 
  lucas 2 [2, 7, 7, 349, 733, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr349, pr733, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83358732083179181 : Nat.Prime 83358732083179181 := 
  lucas 2 [2, 2, 5, 23, 3851, 47056513883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr3851, pr47056513883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83358732083179183 : PrimeCert.Good 11 83358732083179183 :=
  fun _ => ⟨1, by decide, by decide, success [83358732083179181] ⟨pr83358732083179181, trivial⟩ (by decide +kernel)⟩
theorem pr4483 : Nat.Prime 4483 := by norm_num
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr1677703 : Nat.Prime 1677703 := 
  lucas 3 [2, 3, 13, 137, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr137, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202247096651 : Nat.Prime 202247096651 := 
  lucas 2 [2, 5, 5, 2411, 1677703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr2411, pr1677703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18606732891893 : Nat.Prime 18606732891893 := 
  lucas 2 [2, 2, 23, 202247096651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr202247096651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83413983554356831 : PrimeCert.Good 11 83413983554356831 :=
  fun _ => ⟨9, by decide, by decide, success [4483, 18606732891893] ⟨pr4483, pr18606732891893, trivial⟩ (by decide +kernel)⟩
theorem item83448204904598731 : PrimeCert.Good 11 83448204904598731 :=
  composite 31 (by decide +kernel)
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr1128737 : Nat.Prime 1128737 := 
  lucas 5 [2, 2, 2, 2, 2, 7, 5039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr5039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr1647251 : Nat.Prime 1647251 := 
  lucas 2 [2, 5, 5, 5, 11, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr11, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83479441897912327 : PrimeCert.Good 11 83479441897912327 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 1069, 1128737, 1647251] ⟨pr2, pr3, pr7, pr1069, pr1128737, pr1647251, trivial⟩ (by decide +kernel)⟩
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr1474283 : Nat.Prime 1474283 := 
  lucas 2 [2, 457, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr457, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1123399 : Nat.Prime 1123399 := 
  lucas 6 [2, 3, 3, 139, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr139, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4493597 : Nat.Prime 4493597 := 
  lucas 2 [2, 2, 1123399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1123399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83506028359312483 : PrimeCert.Good 11 83506028359312483 :=
  fun _ => ⟨7, by decide, by decide, success [5, 2521, 1474283, 4493597] ⟨pr5, pr2521, pr1474283, pr4493597, trivial⟩ (by decide +kernel)⟩
theorem item83648329086340339 : PrimeCert.Good 11 83648329086340339 :=
  composite 6747973 (by decide +kernel)
theorem item83649940713672379 : PrimeCert.Good 11 83649940713672379 :=
  composite 59 (by decide +kernel)
theorem item83663191298377231 : PrimeCert.Good 11 83663191298377231 :=
  composite 47 (by decide +kernel)
theorem item83676644573983927 : PrimeCert.Good 11 83676644573983927 :=
  composite 80713 (by decide +kernel)
theorem item83708089260679879 : PrimeCert.Good 11 83708089260679879 :=
  composite 41 (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr198437 : Nat.Prime 198437 := 
  lucas 2 [2, 2, 7, 19, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4762489 : Nat.Prime 4762489 := 
  lucas 22 [2, 2, 2, 3, 198437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr198437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr47185703 : Nat.Prime 47185703 := 
  lucas 5 [2, 19, 443, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr443, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83821079027548123 : PrimeCert.Good 11 83821079027548123 :=
  fun _ => ⟨5, by decide, by decide, success [373, 4762489, 47185703] ⟨pr373, pr4762489, pr47185703, trivial⟩ (by decide +kernel)⟩
theorem item83905407518906887 : PrimeCert.Good 11 83905407518906887 :=
  composite 151 (by decide +kernel)
theorem item83969603410143931 : PrimeCert.Good 11 83969603410143931 :=
  composite 20357 (by decide +kernel)
theorem item83991539740877287 : PrimeCert.Good 11 83991539740877287 :=
  composite 127 (by decide +kernel)
theorem item84055247450667151 : PrimeCert.Good 11 84055247450667151 :=
  composite 97 (by decide +kernel)
theorem item84075191772902107 : PrimeCert.Good 11 84075191772902107 :=
  composite 31 (by decide +kernel)
theorem item84092035772564107 : PrimeCert.Good 11 84092035772564107 :=
  composite 18228017 (by decide +kernel)
theorem item84120697650294979 : PrimeCert.Good 11 84120697650294979 :=
  composite 947 (by decide +kernel)
theorem item84143630145730579 : PrimeCert.Good 11 84143630145730579 :=
  composite 173 (by decide +kernel)
theorem item84217485203473903 : PrimeCert.Good 11 84217485203473903 :=
  composite 40213 (by decide +kernel)
theorem item84237178359910003 : PrimeCert.Good 11 84237178359910003 :=
  composite 23 (by decide +kernel)
theorem item84240464486377795 : PrimeCert.Good 11 84240464486377795 :=
  composite 5 (by decide +kernel)
theorem item84298791366834739 : PrimeCert.Good 11 84298791366834739 :=
  composite 23 (by decide +kernel)
theorem item84331400455894939 : PrimeCert.Good 11 84331400455894939 :=
  composite 227 (by decide +kernel)
theorem item84338968171626079 : PrimeCert.Good 11 84338968171626079 :=
  composite 53281 (by decide +kernel)
theorem item84363293379308731 : PrimeCert.Good 11 84363293379308731 :=
  composite 2773387 (by decide +kernel)
theorem item84418365237418951 : PrimeCert.Good 11 84418365237418951 :=
  composite 23 (by decide +kernel)
theorem item84510165880458907 : PrimeCert.Good 11 84510165880458907 :=
  composite 2549 (by decide +kernel)
theorem item84590329020948727 : PrimeCert.Good 11 84590329020948727 :=
  composite 17 (by decide +kernel)
theorem item84591662162276887 : PrimeCert.Good 11 84591662162276887 :=
  composite 7937 (by decide +kernel)
theorem item84677844593340979 : PrimeCert.Good 11 84677844593340979 :=
  composite 59 (by decide +kernel)
theorem item84721880586396283 : PrimeCert.Good 11 84721880586396283 :=
  composite 17 (by decide +kernel)
theorem item84732420237221527 : PrimeCert.Good 11 84732420237221527 :=
  composite 977 (by decide +kernel)
theorem item84770321176598983 : PrimeCert.Good 11 84770321176598983 :=
  composite 499 (by decide +kernel)
theorem item84774777893421739 : PrimeCert.Good 11 84774777893421739 :=
  composite 5297 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr10169 : Nat.Prime 10169 := 
  lucas 3 [2, 2, 2, 31, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr41306479 : Nat.Prime 41306479 := 
  lucas 3 [2, 3, 677, 10169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr677, pr10169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr342153337 : Nat.Prime 342153337 := 
  lucas 5 [2, 2, 2, 3, 7, 23, 73, 1213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr23, pr73, pr1213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item84798897777422539 : PrimeCert.Good 11 84798897777422539 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 41306479, 342153337] ⟨pr2, pr3, pr41306479, pr342153337, trivial⟩ (by decide +kernel)⟩
theorem item84845656732379083 : PrimeCert.Good 11 84845656732379083 :=
  composite 47 (by decide +kernel)
theorem item84892395131563723 : PrimeCert.Good 11 84892395131563723 :=
  composite 11 (by decide +kernel)
theorem item84909999283713979 : PrimeCert.Good 11 84909999283713979 :=
  composite 107 (by decide +kernel)
theorem item85026255622633987 : PrimeCert.Good 11 85026255622633987 :=
  composite 227 (by decide +kernel)
theorem item85077899904637879 : PrimeCert.Good 11 85077899904637879 :=
  composite 100621 (by decide +kernel)
theorem item85078872319207687 : PrimeCert.Good 11 85078872319207687 :=
  composite 263 (by decide +kernel)
theorem item85106305089914623 : PrimeCert.Good 11 85106305089914623 :=
  composite 2719 (by decide +kernel)
theorem item85137519898505923 : PrimeCert.Good 11 85137519898505923 :=
  composite 66749 (by decide +kernel)
theorem item85143072288166027 : PrimeCert.Good 11 85143072288166027 :=
  composite 42697 (by decide +kernel)
theorem item85173425837808127 : PrimeCert.Good 11 85173425837808127 :=
  composite 269 (by decide +kernel)
theorem item85174021764650239 : PrimeCert.Good 11 85174021764650239 :=
  composite 53 (by decide +kernel)
theorem item85174900040133439 : PrimeCert.Good 11 85174900040133439 :=
  composite 29 (by decide +kernel)
theorem item85227466618047931 : PrimeCert.Good 11 85227466618047931 :=
  composite 1225123 (by decide +kernel)
theorem item85266972718191331 : PrimeCert.Good 11 85266972718191331 :=
  composite 643 (by decide +kernel)
theorem pr15973 : Nat.Prime 15973 := 
  lucas 7 [2, 2, 3, 11, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr670867 : Nat.Prime 670867 := 
  lucas 3 [2, 3, 7, 15973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr15973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr6979487 : Nat.Prime 6979487 := 
  lucas 5 [2, 17, 103, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr103, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28430971171750489 : Nat.Prime 28430971171750489 := 
  lucas 7 [2, 2, 2, 3, 11, 23, 670867, 6979487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr23, pr670867, pr6979487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item85292913515251723 : PrimeCert.Good 11 85292913515251723 :=
  fun _ => ⟨8, by decide, by decide, success [3, 28430971171750489] ⟨pr3, pr28430971171750489, trivial⟩ (by decide +kernel)⟩
theorem pr4339 : Nat.Prime 4339 := by norm_num
theorem pr6029 : Nat.Prime 6029 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr238591 : Nat.Prime 238591 := 
  lucas 3 [2, 3, 3, 5, 11, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1087497779 : Nat.Prime 1087497779 := 
  lucas 2 [2, 43, 53, 238591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr53, pr238591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item85346274334546051 : PrimeCert.Good 11 85346274334546051 :=
  fun _ => ⟨2, by decide, by decide, success [3, 4339, 6029, 1087497779] ⟨pr3, pr4339, pr6029, pr1087497779, trivial⟩ (by decide +kernel)⟩
theorem item85384665669177331 : PrimeCert.Good 11 85384665669177331 :=
  composite 53 (by decide +kernel)
theorem item85426377707598523 : PrimeCert.Good 11 85426377707598523 :=
  composite 151 (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr22621 : Nat.Prime 22621 := 
  lucas 2 [2, 2, 3, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62921 : Nat.Prime 62921 := 
  lucas 14 [2, 2, 2, 5, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr377527 : Nat.Prime 377527 := 
  lucas 6 [2, 3, 62921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr62921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2265163 : Nat.Prime 2265163 := 
  lucas 2 [2, 3, 377527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr377527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81545869 : Nat.Prime 81545869 := 
  lucas 2 [2, 2, 3, 3, 2265163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr2265163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1262330052121 : Nat.Prime 1262330052121 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 43, 81545869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr43, pr81545869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item85665504327087679 : PrimeCert.Good 11 85665504327087679 :=
  fun _ => ⟨8, by decide, by decide, success [3, 22621, 1262330052121] ⟨pr3, pr22621, pr1262330052121, trivial⟩ (by decide +kernel)⟩
theorem item85690742099399683 : PrimeCert.Good 11 85690742099399683 :=
  composite 89 (by decide +kernel)
theorem item85721624275748479 : PrimeCert.Good 11 85721624275748479 :=
  composite 251 (by decide +kernel)
theorem item85728093158529439 : PrimeCert.Good 11 85728093158529439 :=
  composite 293 (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr4643 : Nat.Prime 4643 := by norm_num
theorem pr287867 : Nat.Prime 287867 := 
  lucas 2 [2, 31, 4643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr4643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13921 : Nat.Prime 13921 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr417631 : Nat.Prime 417631 := 
  lucas 13 [2, 3, 5, 13921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86007550884201187 : PrimeCert.Good 11 86007550884201187 :=
  fun _ => ⟨1, by decide, by decide, success [5, 199, 719, 287867, 417631] ⟨pr5, pr199, pr719, pr287867, pr417631, trivial⟩ (by decide +kernel)⟩
theorem item86082008576708239 : PrimeCert.Good 11 86082008576708239 :=
  composite 211 (by decide +kernel)
theorem item86143055770783951 : PrimeCert.Good 11 86143055770783951 :=
  composite 12588911 (by decide +kernel)
theorem item86205804781162579 : PrimeCert.Good 11 86205804781162579 :=
  composite 421 (by decide +kernel)
theorem item86220726483604903 : PrimeCert.Good 11 86220726483604903 :=
  composite 1307 (by decide +kernel)
def entries : List ℕ := [82368304972037179, 82373282621709703, 82393996467507523, 82434055974569503, 82439210937097123, 82462428208563883, 82479049944320527, 82483388592425503, 82511048853807127, 82517460351975079, 82710709581110587, 82785216312016639, 82885458181205023, 82999422911487139, 83037363091062739, 83068571672508283, 83164737576479479, 83186796824714851, 83210530011334387, 83323090411329679, 83346760027368727, 83358732083179183, 83413983554356831, 83448204904598731, 83479441897912327, 83506028359312483, 83648329086340339, 83649940713672379, 83663191298377231, 83676644573983927, 83708089260679879, 83821079027548123, 83905407518906887, 83969603410143931, 83991539740877287, 84055247450667151, 84075191772902107, 84092035772564107, 84120697650294979, 84143630145730579, 84217485203473903, 84237178359910003, 84240464486377795, 84298791366834739, 84331400455894939, 84338968171626079, 84363293379308731, 84418365237418951, 84510165880458907, 84590329020948727, 84591662162276887, 84677844593340979, 84721880586396283, 84732420237221527, 84770321176598983, 84774777893421739, 84798897777422539, 84845656732379083, 84892395131563723, 84909999283713979, 85026255622633987, 85077899904637879, 85078872319207687, 85106305089914623, 85137519898505923, 85143072288166027, 85173425837808127, 85174021764650239, 85174900040133439, 85227466618047931, 85266972718191331, 85292913515251723, 85346274334546051, 85384665669177331, 85426377707598523, 85665504327087679, 85690742099399683, 85721624275748479, 85728093158529439, 86007550884201187, 86082008576708239, 86143055770783951, 86205804781162579, 86220726483604903]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item82368304972037179 (
  cons item82373282621709703 (
  cons item82393996467507523 (
  cons item82434055974569503 (
  cons item82439210937097123 (
  cons item82462428208563883 (
  cons item82479049944320527 (
  cons item82483388592425503 (
  cons item82511048853807127 (
  cons item82517460351975079 (
  cons item82710709581110587 (
  cons item82785216312016639 (
  cons item82885458181205023 (
  cons item82999422911487139 (
  cons item83037363091062739 (
  cons item83068571672508283 (
  cons item83164737576479479 (
  cons item83186796824714851 (
  cons item83210530011334387 (
  cons item83323090411329679 (
  cons item83346760027368727 (
  cons item83358732083179183 (
  cons item83413983554356831 (
  cons item83448204904598731 (
  cons item83479441897912327 (
  cons item83506028359312483 (
  cons item83648329086340339 (
  cons item83649940713672379 (
  cons item83663191298377231 (
  cons item83676644573983927 (
  cons item83708089260679879 (
  cons item83821079027548123 (
  cons item83905407518906887 (
  cons item83969603410143931 (
  cons item83991539740877287 (
  cons item84055247450667151 (
  cons item84075191772902107 (
  cons item84092035772564107 (
  cons item84120697650294979 (
  cons item84143630145730579 (
  cons item84217485203473903 (
  cons item84237178359910003 (
  cons item84240464486377795 (
  cons item84298791366834739 (
  cons item84331400455894939 (
  cons item84338968171626079 (
  cons item84363293379308731 (
  cons item84418365237418951 (
  cons item84510165880458907 (
  cons item84590329020948727 (
  cons item84591662162276887 (
  cons item84677844593340979 (
  cons item84721880586396283 (
  cons item84732420237221527 (
  cons item84770321176598983 (
  cons item84774777893421739 (
  cons item84798897777422539 (
  cons item84845656732379083 (
  cons item84892395131563723 (
  cons item84909999283713979 (
  cons item85026255622633987 (
  cons item85077899904637879 (
  cons item85078872319207687 (
  cons item85106305089914623 (
  cons item85137519898505923 (
  cons item85143072288166027 (
  cons item85173425837808127 (
  cons item85174021764650239 (
  cons item85174900040133439 (
  cons item85227466618047931 (
  cons item85266972718191331 (
  cons item85292913515251723 (
  cons item85346274334546051 (
  cons item85384665669177331 (
  cons item85426377707598523 (
  cons item85665504327087679 (
  cons item85690742099399683 (
  cons item85721624275748479 (
  cons item85728093158529439 (
  cons item86007550884201187 (
  cons item86082008576708239 (
  cons item86143055770783951 (
  cons item86205804781162579 (
  cons item86220726483604903 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b26
