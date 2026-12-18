import Basic
namespace Sieve.Rem7b18
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item55697514053909407 : PrimeCert.Good 11 55697514053909407 :=
  composite 499 (by decide +kernel)
theorem item55739437418530303 : PrimeCert.Good 11 55739437418530303 :=
  composite 59 (by decide +kernel)
theorem item55875330897526879 : PrimeCert.Good 11 55875330897526879 :=
  composite 149 (by decide +kernel)
theorem item56013830223718651 : PrimeCert.Good 11 56013830223718651 :=
  composite 11621 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr211559 : Nat.Prime 211559 := 
  lucas 17 [2, 139, 761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139, pr761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1692473 : Nat.Prime 1692473 := 
  lucas 3 [2, 2, 2, 211559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr211559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr396038683 : Nat.Prime 396038683 := 
  lucas 3 [2, 3, 3, 13, 1692473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr1692473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr45641 : Nat.Prime 45641 := 
  lucas 11 [2, 2, 2, 5, 7, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91283 : Nat.Prime 91283 := 
  lucas 2 [2, 45641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr45641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1807579955014451 : Nat.Prime 1807579955014451 := 
  lucas 6 [2, 5, 5, 91283, 396038683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr91283, pr396038683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item56034978605447983 : PrimeCert.Good 11 56034978605447983 :=
  fun _ => ⟨1, by decide, by decide, success [31, 1807579955014451] ⟨pr31, pr1807579955014451, trivial⟩ (by decide +kernel)⟩
theorem item56088096994772179 : PrimeCert.Good 11 56088096994772179 :=
  composite 2443783 (by decide +kernel)
theorem item56101908406531723 : PrimeCert.Good 11 56101908406531723 :=
  composite 41 (by decide +kernel)
theorem item56136160921413283 : PrimeCert.Good 11 56136160921413283 :=
  composite 282221 (by decide +kernel)
theorem item56193033338273131 : PrimeCert.Good 11 56193033338273131 :=
  composite 29 (by decide +kernel)
theorem item56225045351578723 : PrimeCert.Good 11 56225045351578723 :=
  composite 43 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr14009 : Nat.Prime 14009 := 
  lucas 3 [2, 2, 2, 17, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28019 : Nat.Prime 28019 := 
  lucas 2 [2, 14009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56039 : Nat.Prime 56039 := 
  lucas 7 [2, 28019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr28019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28579891 : Nat.Prime 28579891 := 
  lucas 3 [2, 3, 5, 17, 56039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr56039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr16233378089 : Nat.Prime 16233378089 := 
  lucas 3 [2, 2, 2, 71, 28579891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr71, pr28579891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item56285131478950987 : PrimeCert.Good 11 56285131478950987 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 41, 4027, 16233378089] ⟨pr3, pr7, pr41, pr4027, pr16233378089, trivial⟩ (by decide +kernel)⟩
theorem item56288645635128883 : PrimeCert.Good 11 56288645635128883 :=
  composite 1613 (by decide +kernel)
theorem item56298005783248723 : PrimeCert.Good 11 56298005783248723 :=
  composite 13 (by decide +kernel)
theorem item56320972394140483 : PrimeCert.Good 11 56320972394140483 :=
  composite 23 (by decide +kernel)
theorem item56325473620120051 : PrimeCert.Good 11 56325473620120051 :=
  composite 34549 (by decide +kernel)
theorem item56350696970236327 : PrimeCert.Good 11 56350696970236327 :=
  composite 113 (by decide +kernel)
theorem item56394799002684151 : PrimeCert.Good 11 56394799002684151 :=
  composite 151 (by decide +kernel)
theorem item56423778388277731 : PrimeCert.Good 11 56423778388277731 :=
  composite 1051 (by decide +kernel)
theorem item56458487324961079 : PrimeCert.Good 11 56458487324961079 :=
  composite 63647 (by decide +kernel)
theorem item56477008392742303 : PrimeCert.Good 11 56477008392742303 :=
  composite 17 (by decide +kernel)
theorem item56507087402795527 : PrimeCert.Good 11 56507087402795527 :=
  composite 14964809 (by decide +kernel)
theorem item56618749263888151 : PrimeCert.Good 11 56618749263888151 :=
  composite 89 (by decide +kernel)
theorem item56679016902707707 : PrimeCert.Good 11 56679016902707707 :=
  composite 77867 (by decide +kernel)
theorem item56709367558540927 : PrimeCert.Good 11 56709367558540927 :=
  composite 101 (by decide +kernel)
theorem item56718643513188427 : PrimeCert.Good 11 56718643513188427 :=
  composite 4608689 (by decide +kernel)
theorem item56725264096942687 : PrimeCert.Good 11 56725264096942687 :=
  composite 9041 (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr338497 : Nat.Prime 338497 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 41, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr41, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr8873360359 : Nat.Prime 8873360359 := 
  lucas 3 [2, 3, 17, 257, 338497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr257, pr338497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1331004053851 : Nat.Prime 1331004053851 := 
  lucas 2 [2, 3, 5, 5, 8873360359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr8873360359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item56771315908906831 : PrimeCert.Good 11 56771315908906831 :=
  fun _ => ⟨7, by decide, by decide, success [13, 17, 193, 1331004053851] ⟨pr13, pr17, pr193, pr1331004053851, trivial⟩ (by decide +kernel)⟩
theorem item56776485017789503 : PrimeCert.Good 11 56776485017789503 :=
  composite 17 (by decide +kernel)
theorem item56826304945757323 : PrimeCert.Good 11 56826304945757323 :=
  composite 23 (by decide +kernel)
theorem item56868019343773639 : PrimeCert.Good 11 56868019343773639 :=
  composite 509 (by decide +kernel)
theorem item56894058463370839 : PrimeCert.Good 11 56894058463370839 :=
  composite 144323 (by decide +kernel)
theorem item56895424900243351 : PrimeCert.Good 11 56895424900243351 :=
  composite 19 (by decide +kernel)
theorem item56933296208423539 : PrimeCert.Good 11 56933296208423539 :=
  composite 1171 (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4889 : Nat.Prime 4889 := by norm_num
theorem pr68447 : Nat.Prime 68447 := 
  lucas 5 [2, 7, 4889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr513501988249 : Nat.Prime 513501988249 := 
  lucas 7 [2, 2, 2, 3, 3, 29, 3593, 68447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr29, pr3593, pr68447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item56963289058449883 : PrimeCert.Good 11 56963289058449883 :=
  fun _ => ⟨6, by decide, by decide, success [3, 103, 359, 513501988249] ⟨pr3, pr103, pr359, pr513501988249, trivial⟩ (by decide +kernel)⟩
theorem item57057198170118379 : PrimeCert.Good 11 57057198170118379 :=
  composite 3839419 (by decide +kernel)
theorem item57059026950902407 : PrimeCert.Good 11 57059026950902407 :=
  composite 89119 (by decide +kernel)
theorem item57088544384504203 : PrimeCert.Good 11 57088544384504203 :=
  composite 3793 (by decide +kernel)
theorem item57125761605583315 : PrimeCert.Good 11 57125761605583315 :=
  composite 5 (by decide +kernel)
theorem item57141171732694183 : PrimeCert.Good 11 57141171732694183 :=
  composite 53 (by decide +kernel)
theorem item57146368558943563 : PrimeCert.Good 11 57146368558943563 :=
  composite 53 (by decide +kernel)
theorem item57153045939558703 : PrimeCert.Good 11 57153045939558703 :=
  composite 653 (by decide +kernel)
theorem item57177724394083939 : PrimeCert.Good 11 57177724394083939 :=
  composite 7933 (by decide +kernel)
theorem item57228786782903887 : PrimeCert.Good 11 57228786782903887 :=
  composite 2026799 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr6551 : Nat.Prime 6551 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11173 : Nat.Prime 11173 := 
  lucas 5 [2, 2, 3, 7, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134077 : Nat.Prime 134077 := 
  lucas 2 [2, 2, 3, 11173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73780427869 : Nat.Prime 73780427869 := 
  lucas 6 [2, 2, 3, 7, 6551, 134077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr6551, pr134077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr309435114482587 : Nat.Prime 309435114482587 := 
  lucas 3 [2, 3, 3, 233, 73780427869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr233, pr73780427869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57245496179278723 : PrimeCert.Good 11 57245496179278723 :=
  fun _ => ⟨7, by decide, by decide, success [5, 37, 309435114482587] ⟨pr5, pr37, pr309435114482587, trivial⟩ (by decide +kernel)⟩
theorem item57256044101752939 : PrimeCert.Good 11 57256044101752939 :=
  composite 10039 (by decide +kernel)
theorem item57284893971904183 : PrimeCert.Good 11 57284893971904183 :=
  composite 13 (by decide +kernel)
theorem item57299309929093327 : PrimeCert.Good 11 57299309929093327 :=
  composite 1789 (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr1873 : Nat.Prime 1873 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr874303 : Nat.Prime 874303 := 
  lucas 3 [2, 3, 11, 13, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3497213 : Nat.Prime 3497213 := 
  lucas 2 [2, 2, 874303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr874303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27907759741 : Nat.Prime 27907759741 := 
  lucas 10 [2, 2, 3, 5, 7, 19, 3497213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr19, pr3497213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57341543692397623 : PrimeCert.Good 11 57341543692397623 :=
  fun _ => ⟨1, by decide, by decide, success [1097, 1873, 27907759741] ⟨pr1097, pr1873, pr27907759741, trivial⟩ (by decide +kernel)⟩
theorem item57353162147233603 : PrimeCert.Good 11 57353162147233603 :=
  composite 7 (by decide +kernel)
theorem item57374006832719683 : PrimeCert.Good 11 57374006832719683 :=
  composite 613007 (by decide +kernel)
theorem item57385521161514583 : PrimeCert.Good 11 57385521161514583 :=
  composite 17 (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr8353 : Nat.Prime 8353 := by norm_num
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr20789 : Nat.Prime 20789 := 
  lucas 2 [2, 2, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57386149690033123 : PrimeCert.Good 11 57386149690033123 :=
  fun _ => ⟨1, by decide, by decide, success [229, 631, 2287, 8353, 20789] ⟨pr229, pr631, pr2287, pr8353, pr20789, trivial⟩ (by decide +kernel)⟩
theorem item57394482406497079 : PrimeCert.Good 11 57394482406497079 :=
  composite 34543 (by decide +kernel)
theorem item57414863668735483 : PrimeCert.Good 11 57414863668735483 :=
  composite 22037 (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr983431 : Nat.Prime 983431 := 
  lucas 14 [2, 3, 3, 5, 7, 7, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr7, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr198997 : Nat.Prime 198997 := 
  lucas 11 [2, 2, 3, 7, 23, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr23, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4170181133 : Nat.Prime 4170181133 := 
  lucas 3 [2, 2, 13, 13, 31, 198997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr31, pr198997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8340362267 : Nat.Prime 8340362267 := 
  lucas 2 [2, 4170181133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr4170181133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57415195632187051 : PrimeCert.Good 11 57415195632187051 :=
  fun _ => ⟨9, by decide, by decide, success [7, 983431, 8340362267] ⟨pr7, pr983431, pr8340362267, trivial⟩ (by decide +kernel)⟩
theorem item57457076550003223 : PrimeCert.Good 11 57457076550003223 :=
  composite 79 (by decide +kernel)
theorem item57502193283277387 : PrimeCert.Good 11 57502193283277387 :=
  composite 499 (by decide +kernel)
theorem item57526419059592127 : PrimeCert.Good 11 57526419059592127 :=
  composite 563 (by decide +kernel)
theorem item57598530360273403 : PrimeCert.Good 11 57598530360273403 :=
  composite 1993 (by decide +kernel)
theorem item57615805858065379 : PrimeCert.Good 11 57615805858065379 :=
  composite 919 (by decide +kernel)
theorem item57739352026518439 : PrimeCert.Good 11 57739352026518439 :=
  composite 3659 (by decide +kernel)
theorem item57785107567128811 : PrimeCert.Good 11 57785107567128811 :=
  composite 389 (by decide +kernel)
theorem item57802765493642551 : PrimeCert.Good 11 57802765493642551 :=
  composite 127 (by decide +kernel)
theorem item57819408395297803 : PrimeCert.Good 11 57819408395297803 :=
  composite 2579 (by decide +kernel)
theorem item57928198932271627 : PrimeCert.Good 11 57928198932271627 :=
  composite 53 (by decide +kernel)
theorem item57955648146711883 : PrimeCert.Good 11 57955648146711883 :=
  composite 11801 (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr41243 : Nat.Prime 41243 := 
  lucas 2 [2, 17, 1213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82487 : Nat.Prime 82487 := 
  lucas 5 [2, 41243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr139297 : Nat.Prime 139297 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7556026469 : Nat.Prime 7556026469 := 
  lucas 2 [2, 2, 71, 191, 139297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr191, pr139297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item57964477847401483 : PrimeCert.Good 11 57964477847401483 :=
  fun _ => ⟨2, by decide, by decide, success [3, 31, 82487, 7556026469] ⟨pr3, pr31, pr82487, pr7556026469, trivial⟩ (by decide +kernel)⟩
theorem item58020150894645283 : PrimeCert.Good 11 58020150894645283 :=
  composite 167 (by decide +kernel)
theorem item58025233647716479 : PrimeCert.Good 11 58025233647716479 :=
  composite 349 (by decide +kernel)
theorem item58121884988739223 : PrimeCert.Good 11 58121884988739223 :=
  composite 61 (by decide +kernel)
theorem item58150792318353487 : PrimeCert.Good 11 58150792318353487 :=
  composite 67 (by decide +kernel)
theorem item58164101939784031 : PrimeCert.Good 11 58164101939784031 :=
  composite 109 (by decide +kernel)
theorem item58193402776902439 : PrimeCert.Good 11 58193402776902439 :=
  composite 15937 (by decide +kernel)
theorem item58219363143293227 : PrimeCert.Good 11 58219363143293227 :=
  composite 2115049 (by decide +kernel)
theorem item58327768446070327 : PrimeCert.Good 11 58327768446070327 :=
  composite 211 (by decide +kernel)
theorem item58452981411284503 : PrimeCert.Good 11 58452981411284503 :=
  composite 38328211 (by decide +kernel)
theorem item58457758137757351 : PrimeCert.Good 11 58457758137757351 :=
  composite 59 (by decide +kernel)
theorem item58478646205721023 : PrimeCert.Good 11 58478646205721023 :=
  composite 29 (by decide +kernel)
theorem item58485564200999707 : PrimeCert.Good 11 58485564200999707 :=
  composite 43 (by decide +kernel)
theorem item58587645558083839 : PrimeCert.Good 11 58587645558083839 :=
  composite 23 (by decide +kernel)
theorem item58621251568395679 : PrimeCert.Good 11 58621251568395679 :=
  composite 67 (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr5992031 : Nat.Prime 5992031 := 
  lucas 11 [2, 5, 11, 19, 47, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr19, pr47, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr142231 : Nat.Prime 142231 := 
  lucas 11 [2, 3, 5, 11, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244637321 : Nat.Prime 244637321 := 
  lucas 3 [2, 2, 2, 5, 43, 142231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr43, pr142231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1957098569 : Nat.Prime 1957098569 := 
  lucas 3 [2, 2, 2, 244637321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr244637321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58634976477518323 : PrimeCert.Good 11 58634976477518323 :=
  fun _ => ⟨7, by decide, by decide, success [5, 5992031, 1957098569] ⟨pr5, pr5992031, pr1957098569, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr14657 : Nat.Prime 14657 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr820793 : Nat.Prime 820793 := 
  lucas 3 [2, 2, 2, 7, 14657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr14657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1641587 : Nat.Prime 1641587 := 
  lucas 2 [2, 820793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr820793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9849523 : Nat.Prime 9849523 := 
  lucas 2 [2, 3, 1641587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1641587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12637 : Nat.Prime 12637 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50549 : Nat.Prime 50549 := 
  lucas 2 [2, 2, 12637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2987301228763 : Nat.Prime 2987301228763 := 
  lucas 3 [2, 3, 50549, 9849523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr50549, pr9849523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29873012287631 : Nat.Prime 29873012287631 := 
  lucas 13 [2, 5, 2987301228763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2987301228763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58700469145194979 : PrimeCert.Good 11 58700469145194979 :=
  fun _ => ⟨6, by decide, by decide, success [3, 5, 131, 29873012287631] ⟨pr3, pr5, pr131, pr29873012287631, trivial⟩ (by decide +kernel)⟩
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr481619 : Nat.Prime 481619 := 
  lucas 2 [2, 257, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr257, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr963239 : Nat.Prime 963239 := 
  lucas 7 [2, 481619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr481619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72577 : Nat.Prime 72577 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2903081 : Nat.Prime 2903081 := 
  lucas 3 [2, 2, 2, 5, 72577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr72577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item58804672090880923 : PrimeCert.Good 11 58804672090880923 :=
  fun _ => ⟨9, by decide, by decide, success [17, 1237, 963239, 2903081] ⟨pr17, pr1237, pr963239, pr2903081, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [55697514053909407, 55739437418530303, 55875330897526879, 56013830223718651, 56034978605447983, 56088096994772179, 56101908406531723, 56136160921413283, 56193033338273131, 56225045351578723, 56285131478950987, 56288645635128883, 56298005783248723, 56320972394140483, 56325473620120051, 56350696970236327, 56394799002684151, 56423778388277731, 56458487324961079, 56477008392742303, 56507087402795527, 56618749263888151, 56679016902707707, 56709367558540927, 56718643513188427, 56725264096942687, 56771315908906831, 56776485017789503, 56826304945757323, 56868019343773639, 56894058463370839, 56895424900243351, 56933296208423539, 56963289058449883, 57057198170118379, 57059026950902407, 57088544384504203, 57125761605583315, 57141171732694183, 57146368558943563, 57153045939558703, 57177724394083939, 57228786782903887, 57245496179278723, 57256044101752939, 57284893971904183, 57299309929093327, 57341543692397623, 57353162147233603, 57374006832719683, 57385521161514583, 57386149690033123, 57394482406497079, 57414863668735483, 57415195632187051, 57457076550003223, 57502193283277387, 57526419059592127, 57598530360273403, 57615805858065379, 57739352026518439, 57785107567128811, 57802765493642551, 57819408395297803, 57928198932271627, 57955648146711883, 57964477847401483, 58020150894645283, 58025233647716479, 58121884988739223, 58150792318353487, 58164101939784031, 58193402776902439, 58219363143293227, 58327768446070327, 58452981411284503, 58457758137757351, 58478646205721023, 58485564200999707, 58587645558083839, 58621251568395679, 58634976477518323, 58700469145194979, 58804672090880923]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item55697514053909407 (
  cons item55739437418530303 (
  cons item55875330897526879 (
  cons item56013830223718651 (
  cons item56034978605447983 (
  cons item56088096994772179 (
  cons item56101908406531723 (
  cons item56136160921413283 (
  cons item56193033338273131 (
  cons item56225045351578723 (
  cons item56285131478950987 (
  cons item56288645635128883 (
  cons item56298005783248723 (
  cons item56320972394140483 (
  cons item56325473620120051 (
  cons item56350696970236327 (
  cons item56394799002684151 (
  cons item56423778388277731 (
  cons item56458487324961079 (
  cons item56477008392742303 (
  cons item56507087402795527 (
  cons item56618749263888151 (
  cons item56679016902707707 (
  cons item56709367558540927 (
  cons item56718643513188427 (
  cons item56725264096942687 (
  cons item56771315908906831 (
  cons item56776485017789503 (
  cons item56826304945757323 (
  cons item56868019343773639 (
  cons item56894058463370839 (
  cons item56895424900243351 (
  cons item56933296208423539 (
  cons item56963289058449883 (
  cons item57057198170118379 (
  cons item57059026950902407 (
  cons item57088544384504203 (
  cons item57125761605583315 (
  cons item57141171732694183 (
  cons item57146368558943563 (
  cons item57153045939558703 (
  cons item57177724394083939 (
  cons item57228786782903887 (
  cons item57245496179278723 (
  cons item57256044101752939 (
  cons item57284893971904183 (
  cons item57299309929093327 (
  cons item57341543692397623 (
  cons item57353162147233603 (
  cons item57374006832719683 (
  cons item57385521161514583 (
  cons item57386149690033123 (
  cons item57394482406497079 (
  cons item57414863668735483 (
  cons item57415195632187051 (
  cons item57457076550003223 (
  cons item57502193283277387 (
  cons item57526419059592127 (
  cons item57598530360273403 (
  cons item57615805858065379 (
  cons item57739352026518439 (
  cons item57785107567128811 (
  cons item57802765493642551 (
  cons item57819408395297803 (
  cons item57928198932271627 (
  cons item57955648146711883 (
  cons item57964477847401483 (
  cons item58020150894645283 (
  cons item58025233647716479 (
  cons item58121884988739223 (
  cons item58150792318353487 (
  cons item58164101939784031 (
  cons item58193402776902439 (
  cons item58219363143293227 (
  cons item58327768446070327 (
  cons item58452981411284503 (
  cons item58457758137757351 (
  cons item58478646205721023 (
  cons item58485564200999707 (
  cons item58587645558083839 (
  cons item58621251568395679 (
  cons item58634976477518323 (
  cons item58700469145194979 (
  cons item58804672090880923 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b18
