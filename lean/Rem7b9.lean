import Basic
namespace Sieve.Rem7b9
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item29754125362207303 : PrimeCert.Good 11 29754125362207303 :=
  composite 41 (by decide +kernel)
theorem item29756543121949687 : PrimeCert.Good 11 29756543121949687 :=
  composite 5409707 (by decide +kernel)
theorem item29758808866715251 : PrimeCert.Good 11 29758808866715251 :=
  composite 457 (by decide +kernel)
theorem item29768255546247187 : PrimeCert.Good 11 29768255546247187 :=
  composite 104801 (by decide +kernel)
theorem item29775164397536527 : PrimeCert.Good 11 29775164397536527 :=
  composite 1033 (by decide +kernel)
theorem item29782836075136579 : PrimeCert.Good 11 29782836075136579 :=
  composite 3943 (by decide +kernel)
theorem item29912604017808103 : PrimeCert.Good 11 29912604017808103 :=
  composite 19 (by decide +kernel)
theorem item29957115301732123 : PrimeCert.Good 11 29957115301732123 :=
  composite 37 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr20743 : Nat.Prime 20743 := 
  lucas 5 [2, 3, 3457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr39898330781 : Nat.Prime 39898330781 := 
  lucas 2 [2, 2, 5, 7, 11, 1249, 20743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr1249, pr20743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item29992333316362603 : PrimeCert.Good 11 29992333316362603 :=
  fun _ => ⟨6, by decide, by decide, success [3, 31, 59, 137, 39898330781] ⟨pr3, pr31, pr59, pr137, pr39898330781, trivial⟩ (by decide +kernel)⟩
theorem item30215533546141423 : PrimeCert.Good 11 30215533546141423 :=
  composite 257 (by decide +kernel)
theorem item30301394199984727 : PrimeCert.Good 11 30301394199984727 :=
  composite 1733 (by decide +kernel)
theorem item30306631075229527 : PrimeCert.Good 11 30306631075229527 :=
  composite 47 (by decide +kernel)
theorem item30321391577964523 : PrimeCert.Good 11 30321391577964523 :=
  composite 43597 (by decide +kernel)
theorem item30360471023739823 : PrimeCert.Good 11 30360471023739823 :=
  composite 47 (by decide +kernel)
theorem item30368473469301391 : PrimeCert.Good 11 30368473469301391 :=
  composite 2053 (by decide +kernel)
theorem item30393985979322403 : PrimeCert.Good 11 30393985979322403 :=
  composite 97 (by decide +kernel)
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr15073 : Nat.Prime 15073 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr107500637 : Nat.Prime 107500637 := 
  lucas 2 [2, 2, 1783, 15073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1783, pr15073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr22145131223 : Nat.Prime 22145131223 := 
  lucas 5 [2, 103, 107500637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr107500637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1372998135827 : Nat.Prime 1372998135827 := 
  lucas 2 [2, 31, 22145131223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr22145131223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item30399551725345639 : PrimeCert.Good 11 30399551725345639 :=
  fun _ => ⟨5, by decide, by decide, success [7, 3163, 1372998135827] ⟨pr7, pr3163, pr1372998135827, trivial⟩ (by decide +kernel)⟩
theorem item30459355818280531 : PrimeCert.Good 11 30459355818280531 :=
  composite 463 (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr105437 : Nat.Prime 105437 := 
  lucas 2 [2, 2, 43, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr632623 : Nat.Prime 632623 := 
  lucas 5 [2, 3, 105437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr105437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item30484489417951003 : PrimeCert.Good 11 30484489417951003 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 23, 251, 353, 563, 632623] ⟨pr2, pr3, pr7, pr23, pr251, pr353, pr563, pr632623, trivial⟩ (by decide +kernel)⟩
theorem item30515084758118131 : PrimeCert.Good 11 30515084758118131 :=
  composite 6113 (by decide +kernel)
theorem item30518709616403179 : PrimeCert.Good 11 30518709616403179 :=
  composite 29 (by decide +kernel)
theorem item30591700778588083 : PrimeCert.Good 11 30591700778588083 :=
  composite 1987 (by decide +kernel)
theorem item30620465594015623 : PrimeCert.Good 11 30620465594015623 :=
  composite 1123 (by decide +kernel)
theorem item30659311626055207 : PrimeCert.Good 11 30659311626055207 :=
  composite 14231093 (by decide +kernel)
theorem item30668343462131587 : PrimeCert.Good 11 30668343462131587 :=
  composite 673 (by decide +kernel)
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr136066841 : Nat.Prime 136066841 := 
  lucas 6 [2, 2, 2, 5, 7, 13, 29, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr13, pr29, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272133683 : Nat.Prime 272133683 := 
  lucas 2 [2, 136066841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr136066841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr218795481133 : Nat.Prime 218795481133 := 
  lucas 7 [2, 2, 3, 67, 272133683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr67, pr272133683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item30688035388233451 : PrimeCert.Good 11 30688035388233451 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 6679, 218795481133] ⟨pr3, pr7, pr6679, pr218795481133, trivial⟩ (by decide +kernel)⟩
theorem item30739093171706707 : PrimeCert.Good 11 30739093171706707 :=
  composite 229 (by decide +kernel)
theorem item30821403350057587 : PrimeCert.Good 11 30821403350057587 :=
  composite 6011 (by decide +kernel)
theorem item30833953494451927 : PrimeCert.Good 11 30833953494451927 :=
  composite 19 (by decide +kernel)
theorem item30904611456179707 : PrimeCert.Good 11 30904611456179707 :=
  composite 67 (by decide +kernel)
theorem item30921992141378587 : PrimeCert.Good 11 30921992141378587 :=
  composite 19 (by decide +kernel)
theorem item30937664766411223 : PrimeCert.Good 11 30937664766411223 :=
  composite 430277 (by decide +kernel)
theorem item30987920497974883 : PrimeCert.Good 11 30987920497974883 :=
  composite 192817 (by decide +kernel)
theorem item31031610820368127 : PrimeCert.Good 11 31031610820368127 :=
  composite 13859 (by decide +kernel)
theorem item31034886272180683 : PrimeCert.Good 11 31034886272180683 :=
  composite 32251 (by decide +kernel)
theorem item31052872854382579 : PrimeCert.Good 11 31052872854382579 :=
  composite 41 (by decide +kernel)
theorem item31076804504366251 : PrimeCert.Good 11 31076804504366251 :=
  composite 2027423 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr53087 : Nat.Prime 53087 := 
  lucas 5 [2, 11, 19, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1274089 : Nat.Prime 1274089 := 
  lucas 7 [2, 2, 2, 3, 53087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr53087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr559962115501 : Nat.Prime 559962115501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 293, 1274089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr293, pr1274089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3107789741030551 : Nat.Prime 3107789741030551 := 
  lucas 13 [2, 3, 5, 5, 37, 559962115501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr37, pr559962115501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31077897410305511 : Nat.Prime 31077897410305511 := 
  lucas 17 [2, 5, 3107789741030551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3107789741030551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31077897410306023 : PrimeCert.Good 11 31077897410306023 :=
  fun _ => ⟨9, by decide, by decide, success [31077897410305511] ⟨pr31077897410305511, trivial⟩ (by decide +kernel)⟩
theorem item31081253013296179 : PrimeCert.Good 11 31081253013296179 :=
  composite 137 (by decide +kernel)
theorem item31092508073752423 : PrimeCert.Good 11 31092508073752423 :=
  composite 1453 (by decide +kernel)
theorem pr3779 : Nat.Prime 3779 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr479891 : Nat.Prime 479891 := 
  lucas 2 [2, 5, 37, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5471 : Nat.Prime 5471 := by norm_num
theorem pr1648803739109 : Nat.Prime 1648803739109 := 
  lucas 2 [2, 2, 157, 5471, 479891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr157, pr5471, pr479891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31154146650464587 : PrimeCert.Good 11 31154146650464587 :=
  fun _ => ⟨5, by decide, by decide, success [5, 3779, 1648803739109] ⟨pr5, pr3779, pr1648803739109, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr7369 : Nat.Prime 7369 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr27539 : Nat.Prime 27539 := 
  lucas 2 [2, 7, 7, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90107609 : Nat.Prime 90107609 := 
  lucas 3 [2, 2, 2, 409, 27539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr409, pr27539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31159667407024879 : PrimeCert.Good 11 31159667407024879 :=
  fun _ => ⟨9, by decide, by decide, success [167, 281, 7369, 90107609] ⟨pr167, pr281, pr7369, pr90107609, trivial⟩ (by decide +kernel)⟩
theorem item31164147860160751 : PrimeCert.Good 11 31164147860160751 :=
  composite 571 (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr202621 : Nat.Prime 202621 := 
  lucas 10 [2, 2, 3, 5, 11, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31175133520401151 : PrimeCert.Good 11 31175133520401151 :=
  fun _ => ⟨5, by decide, by decide, success [17, 1117, 1481, 5471, 202621] ⟨pr17, pr1117, pr1481, pr5471, pr202621, trivial⟩ (by decide +kernel)⟩
theorem item31220552731990003 : PrimeCert.Good 11 31220552731990003 :=
  composite 25343 (by decide +kernel)
theorem item31223386857786631 : PrimeCert.Good 11 31223386857786631 :=
  composite 3924617 (by decide +kernel)
theorem item31229627847514531 : PrimeCert.Good 11 31229627847514531 :=
  composite 1998559 (by decide +kernel)
theorem item31271083897036939 : PrimeCert.Good 11 31271083897036939 :=
  composite 19 (by decide +kernel)
theorem item31361310137783887 : PrimeCert.Good 11 31361310137783887 :=
  composite 26161 (by decide +kernel)
theorem item31381492871956039 : PrimeCert.Good 11 31381492871956039 :=
  composite 11953 (by decide +kernel)
theorem item31418526220456867 : PrimeCert.Good 11 31418526220456867 :=
  composite 29 (by decide +kernel)
theorem item31426451182074139 : PrimeCert.Good 11 31426451182074139 :=
  composite 196657 (by decide +kernel)
theorem item31499683218846007 : PrimeCert.Good 11 31499683218846007 :=
  composite 11 (by decide +kernel)
theorem item31528377455600131 : PrimeCert.Good 11 31528377455600131 :=
  composite 19 (by decide +kernel)
theorem item31565896748843227 : PrimeCert.Good 11 31565896748843227 :=
  composite 37307 (by decide +kernel)
theorem item31580934740429551 : PrimeCert.Good 11 31580934740429551 :=
  composite 2857 (by decide +kernel)
theorem item31665200761945951 : PrimeCert.Good 11 31665200761945951 :=
  composite 19 (by decide +kernel)
theorem item31671452292748927 : PrimeCert.Good 11 31671452292748927 :=
  composite 311 (by decide +kernel)
theorem item31676430621456583 : PrimeCert.Good 11 31676430621456583 :=
  composite 3413 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5994041 : Nat.Prime 5994041 := 
  lucas 6 [2, 2, 2, 5, 13, 11527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr11527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr1367851 : Nat.Prime 1367851 := 
  lucas 2 [2, 3, 5, 5, 11, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1761792089 : Nat.Prime 1761792089 := 
  lucas 3 [2, 2, 2, 7, 23, 1367851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr23, pr1367851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31680762044824951 : PrimeCert.Good 11 31680762044824951 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5994041, 1761792089] ⟨pr3, pr5994041, pr1761792089, trivial⟩ (by decide +kernel)⟩
theorem item31707669689329327 : PrimeCert.Good 11 31707669689329327 :=
  composite 271 (by decide +kernel)
theorem item31742759429788327 : PrimeCert.Good 11 31742759429788327 :=
  composite 28663 (by decide +kernel)
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr19421 : Nat.Prime 19421 := 
  lucas 3 [2, 2, 5, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50593 : Nat.Prime 50593 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31798732863673339 : PrimeCert.Good 11 31798732863673339 :=
  fun _ => ⟨3, by decide, by decide, success [29, 953, 1171, 19421, 50593] ⟨pr29, pr953, pr1171, pr19421, pr50593, trivial⟩ (by decide +kernel)⟩
theorem item31823107523502451 : PrimeCert.Good 11 31823107523502451 :=
  composite 13 (by decide +kernel)
theorem item31832985664059379 : PrimeCert.Good 11 31832985664059379 :=
  composite 701 (by decide +kernel)
theorem item31858240301437687 : PrimeCert.Good 11 31858240301437687 :=
  composite 29 (by decide +kernel)
theorem item31886795012760223 : PrimeCert.Good 11 31886795012760223 :=
  composite 367 (by decide +kernel)
theorem item31937141730425731 : PrimeCert.Good 11 31937141730425731 :=
  composite 5981 (by decide +kernel)
theorem item31941038179494907 : PrimeCert.Good 11 31941038179494907 :=
  composite 37 (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr50627 : Nat.Prime 50627 := 
  lucas 2 [2, 17, 1489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911691017 : Nat.Prime 911691017 := 
  lucas 3 [2, 2, 2, 2251, 50627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2251, pr50627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4566419617724513 : Nat.Prime 4566419617724513 := 
  lucas 3 [2, 2, 2, 2, 2, 193, 811, 911691017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr193, pr811, pr911691017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item31964937324071623 : PrimeCert.Good 11 31964937324071623 :=
  fun _ => ⟨5, by decide, by decide, success [7, 4566419617724513] ⟨pr7, pr4566419617724513, trivial⟩ (by decide +kernel)⟩
theorem item32005233862276903 : PrimeCert.Good 11 32005233862276903 :=
  composite 7417 (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr91253 : Nat.Prime 91253 := 
  lucas 2 [2, 2, 7, 3259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr3259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item32041741780650751 : PrimeCert.Good 11 32041741780650751 :=
  fun _ => ⟨11, by decide, by decide, success [17, 31, 521, 677, 1889, 91253] ⟨pr17, pr31, pr521, pr677, pr1889, pr91253, trivial⟩ (by decide +kernel)⟩
theorem item32083702342831231 : PrimeCert.Good 11 32083702342831231 :=
  composite 23 (by decide +kernel)
theorem item32224075472913451 : PrimeCert.Good 11 32224075472913451 :=
  composite 97 (by decide +kernel)
theorem item32283406583628631 : PrimeCert.Good 11 32283406583628631 :=
  composite 48593 (by decide +kernel)
theorem item32302689389343223 : PrimeCert.Good 11 32302689389343223 :=
  composite 23 (by decide +kernel)
theorem item32438112502960123 : PrimeCert.Good 11 32438112502960123 :=
  composite 2837599 (by decide +kernel)
theorem item32453390585130523 : PrimeCert.Good 11 32453390585130523 :=
  composite 677 (by decide +kernel)
def entries : List ℕ := [29754125362207303, 29756543121949687, 29758808866715251, 29768255546247187, 29775164397536527, 29782836075136579, 29912604017808103, 29957115301732123, 29992333316362603, 30215533546141423, 30301394199984727, 30306631075229527, 30321391577964523, 30360471023739823, 30368473469301391, 30393985979322403, 30399551725345639, 30459355818280531, 30484489417951003, 30515084758118131, 30518709616403179, 30591700778588083, 30620465594015623, 30659311626055207, 30668343462131587, 30688035388233451, 30739093171706707, 30821403350057587, 30833953494451927, 30904611456179707, 30921992141378587, 30937664766411223, 30987920497974883, 31031610820368127, 31034886272180683, 31052872854382579, 31076804504366251, 31077897410306023, 31081253013296179, 31092508073752423, 31154146650464587, 31159667407024879, 31164147860160751, 31175133520401151, 31220552731990003, 31223386857786631, 31229627847514531, 31271083897036939, 31361310137783887, 31381492871956039, 31418526220456867, 31426451182074139, 31499683218846007, 31528377455600131, 31565896748843227, 31580934740429551, 31665200761945951, 31671452292748927, 31676430621456583, 31680762044824951, 31707669689329327, 31742759429788327, 31798732863673339, 31823107523502451, 31832985664059379, 31858240301437687, 31886795012760223, 31937141730425731, 31941038179494907, 31964937324071623, 32005233862276903, 32041741780650751, 32083702342831231, 32224075472913451, 32283406583628631, 32302689389343223, 32438112502960123, 32453390585130523]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item29754125362207303 (
  cons item29756543121949687 (
  cons item29758808866715251 (
  cons item29768255546247187 (
  cons item29775164397536527 (
  cons item29782836075136579 (
  cons item29912604017808103 (
  cons item29957115301732123 (
  cons item29992333316362603 (
  cons item30215533546141423 (
  cons item30301394199984727 (
  cons item30306631075229527 (
  cons item30321391577964523 (
  cons item30360471023739823 (
  cons item30368473469301391 (
  cons item30393985979322403 (
  cons item30399551725345639 (
  cons item30459355818280531 (
  cons item30484489417951003 (
  cons item30515084758118131 (
  cons item30518709616403179 (
  cons item30591700778588083 (
  cons item30620465594015623 (
  cons item30659311626055207 (
  cons item30668343462131587 (
  cons item30688035388233451 (
  cons item30739093171706707 (
  cons item30821403350057587 (
  cons item30833953494451927 (
  cons item30904611456179707 (
  cons item30921992141378587 (
  cons item30937664766411223 (
  cons item30987920497974883 (
  cons item31031610820368127 (
  cons item31034886272180683 (
  cons item31052872854382579 (
  cons item31076804504366251 (
  cons item31077897410306023 (
  cons item31081253013296179 (
  cons item31092508073752423 (
  cons item31154146650464587 (
  cons item31159667407024879 (
  cons item31164147860160751 (
  cons item31175133520401151 (
  cons item31220552731990003 (
  cons item31223386857786631 (
  cons item31229627847514531 (
  cons item31271083897036939 (
  cons item31361310137783887 (
  cons item31381492871956039 (
  cons item31418526220456867 (
  cons item31426451182074139 (
  cons item31499683218846007 (
  cons item31528377455600131 (
  cons item31565896748843227 (
  cons item31580934740429551 (
  cons item31665200761945951 (
  cons item31671452292748927 (
  cons item31676430621456583 (
  cons item31680762044824951 (
  cons item31707669689329327 (
  cons item31742759429788327 (
  cons item31798732863673339 (
  cons item31823107523502451 (
  cons item31832985664059379 (
  cons item31858240301437687 (
  cons item31886795012760223 (
  cons item31937141730425731 (
  cons item31941038179494907 (
  cons item31964937324071623 (
  cons item32005233862276903 (
  cons item32041741780650751 (
  cons item32083702342831231 (
  cons item32224075472913451 (
  cons item32283406583628631 (
  cons item32302689389343223 (
  cons item32438112502960123 (
  cons item32453390585130523 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b9
