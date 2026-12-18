import Basic
namespace Sieve.Rem7b17
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item51693383716935307 : PrimeCert.Good 11 51693383716935307 :=
  composite 433 (by decide +kernel)
theorem item51806595488505883 : PrimeCert.Good 11 51806595488505883 :=
  composite 304751 (by decide +kernel)
theorem item51911064606099931 : PrimeCert.Good 11 51911064606099931 :=
  composite 2473 (by decide +kernel)
theorem item51912744438972607 : PrimeCert.Good 11 51912744438972607 :=
  composite 31 (by decide +kernel)
theorem item51936247125791323 : PrimeCert.Good 11 51936247125791323 :=
  composite 26951 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr84871 : Nat.Prime 84871 := 
  lucas 3 [2, 3, 3, 5, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr5229337 : Nat.Prime 5229337 := 
  lucas 5 [2, 2, 2, 3, 7, 17, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr17, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20917349 : Nat.Prime 20917349 := 
  lucas 2 [2, 2, 5229337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5229337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41834699 : Nat.Prime 41834699 := 
  lucas 2 [2, 20917349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20917349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51948137121807103 : PrimeCert.Good 11 51948137121807103 :=
  fun _ => ⟨2, by decide, by decide, success [3, 4877, 84871, 41834699] ⟨pr3, pr4877, pr84871, pr41834699, trivial⟩ (by decide +kernel)⟩
theorem item51974349155975527 : PrimeCert.Good 11 51974349155975527 :=
  composite 27793 (by decide +kernel)
theorem item52038137772891223 : PrimeCert.Good 11 52038137772891223 :=
  composite 1427 (by decide +kernel)
theorem item52052160278062627 : PrimeCert.Good 11 52052160278062627 :=
  composite 53 (by decide +kernel)
theorem item52076425350989383 : PrimeCert.Good 11 52076425350989383 :=
  composite 31 (by decide +kernel)
theorem item52094620653129583 : PrimeCert.Good 11 52094620653129583 :=
  composite 10045741 (by decide +kernel)
theorem item52391404547522539 : PrimeCert.Good 11 52391404547522539 :=
  composite 1315591 (by decide +kernel)
theorem item52409254215310423 : PrimeCert.Good 11 52409254215310423 :=
  composite 3353813 (by decide +kernel)
theorem item52506695649976423 : PrimeCert.Good 11 52506695649976423 :=
  composite 59 (by decide +kernel)
theorem item52529942892994207 : PrimeCert.Good 11 52529942892994207 :=
  composite 2477 (by decide +kernel)
theorem item52580577352539751 : PrimeCert.Good 11 52580577352539751 :=
  composite 12409 (by decide +kernel)
theorem item52600507916872903 : PrimeCert.Good 11 52600507916872903 :=
  composite 13 (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr349007 : Nat.Prime 349007 := 
  lucas 5 [2, 7, 97, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr97, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20940421 : Nat.Prime 20940421 := 
  lucas 2 [2, 2, 3, 5, 349007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr349007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr335046737 : Nat.Prime 335046737 := 
  lucas 3 [2, 2, 2, 2, 20940421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr20940421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204783246028297 : Nat.Prime 204783246028297 := 
  lucas 5 [2, 2, 2, 3, 3, 13, 653, 335046737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr653, pr335046737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item52629294229272331 : PrimeCert.Good 11 52629294229272331 :=
  fun _ => ⟨1, by decide, by decide, success [257, 204783246028297] ⟨pr257, pr204783246028297, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr37139 : Nat.Prime 37139 := 
  lucas 2 [2, 31, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr198811 : Nat.Prime 198811 := 
  lucas 3 [2, 3, 3, 5, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249567090440201 : Nat.Prime 249567090440201 := 
  lucas 3 [2, 2, 2, 5, 5, 13, 13, 37139, 198811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr13, pr13, pr37139, pr198811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item52658656082882539 : PrimeCert.Good 11 52658656082882539 :=
  fun _ => ⟨7, by decide, by decide, success [211, 249567090440201] ⟨pr211, pr249567090440201, trivial⟩ (by decide +kernel)⟩
theorem item52670947161475339 : PrimeCert.Good 11 52670947161475339 :=
  composite 597733621 (by decide +kernel)
theorem item52675374234325147 : PrimeCert.Good 11 52675374234325147 :=
  composite 198959 (by decide +kernel)
theorem item52760566911890023 : PrimeCert.Good 11 52760566911890023 :=
  composite 131 (by decide +kernel)
theorem item52818861501541951 : PrimeCert.Good 11 52818861501541951 :=
  composite 71 (by decide +kernel)
theorem item52853546236584139 : PrimeCert.Good 11 52853546236584139 :=
  composite 29 (by decide +kernel)
theorem item52871648423861779 : PrimeCert.Good 11 52871648423861779 :=
  composite 281 (by decide +kernel)
theorem item52903776608280151 : PrimeCert.Good 11 52903776608280151 :=
  composite 191 (by decide +kernel)
theorem item52912279028143627 : PrimeCert.Good 11 52912279028143627 :=
  composite 4079 (by decide +kernel)
theorem item52949870537450587 : PrimeCert.Good 11 52949870537450587 :=
  composite 137 (by decide +kernel)
theorem item52952508869349751 : PrimeCert.Good 11 52952508869349751 :=
  composite 593 (by decide +kernel)
theorem item52968631535631151 : PrimeCert.Good 11 52968631535631151 :=
  composite 29 (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr170081 : Nat.Prime 170081 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr110083 : Nat.Prime 110083 := 
  lucas 2 [2, 3, 7, 2621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr2621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12329297 : Nat.Prime 12329297 := 
  lucas 5 [2, 2, 2, 2, 7, 110083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr110083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103861997929 : Nat.Prime 103861997929 := 
  lucas 19 [2, 2, 2, 3, 3, 3, 3, 13, 12329297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr13, pr12329297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item52994857409286811 : PrimeCert.Good 11 52994857409286811 :=
  fun _ => ⟨6, by decide, by decide, success [3, 170081, 103861997929] ⟨pr3, pr170081, pr103861997929, trivial⟩ (by decide +kernel)⟩
theorem item53020641816415879 : PrimeCert.Good 11 53020641816415879 :=
  composite 108643 (by decide +kernel)
theorem item53083521193639939 : PrimeCert.Good 11 53083521193639939 :=
  composite 41759 (by decide +kernel)
theorem item53189851433711731 : PrimeCert.Good 11 53189851433711731 :=
  composite 467 (by decide +kernel)
theorem item53203701774247207 : PrimeCert.Good 11 53203701774247207 :=
  composite 307 (by decide +kernel)
theorem item53232312270305851 : PrimeCert.Good 11 53232312270305851 :=
  composite 1129391 (by decide +kernel)
theorem item53250671594761783 : PrimeCert.Good 11 53250671594761783 :=
  composite 33877927 (by decide +kernel)
theorem item53272169316643327 : PrimeCert.Good 11 53272169316643327 :=
  composite 43 (by decide +kernel)
theorem item53331224470464571 : PrimeCert.Good 11 53331224470464571 :=
  composite 283 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr94847 : Nat.Prime 94847 := 
  lucas 5 [2, 47, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr5096698393 : Nat.Prime 5096698393 := 
  lucas 5 [2, 2, 2, 3, 2239, 94847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2239, pr94847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143910375824749 : Nat.Prime 143910375824749 := 
  lucas 6 [2, 2, 3, 13, 181, 5096698393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr181, pr5096698393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item53390749430981887 : PrimeCert.Good 11 53390749430981887 :=
  fun _ => ⟨3, by decide, by decide, success [7, 53, 143910375824749] ⟨pr7, pr53, pr143910375824749, trivial⟩ (by decide +kernel)⟩
theorem item53459476868496679 : PrimeCert.Good 11 53459476868496679 :=
  composite 89 (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr16931 : Nat.Prime 16931 := 
  lucas 2 [2, 5, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2928013279 : Nat.Prime 2928013279 := 
  lucas 11 [2, 3, 19, 37, 41, 16931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr37, pr41, pr16931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item53492498260879939 : PrimeCert.Good 11 53492498260879939 :=
  fun _ => ⟨9, by decide, by decide, success [83, 103, 2137, 2928013279] ⟨pr83, pr103, pr2137, pr2928013279, trivial⟩ (by decide +kernel)⟩
theorem item53541298029455107 : PrimeCert.Good 11 53541298029455107 :=
  composite 73 (by decide +kernel)
theorem item53571094674091639 : PrimeCert.Good 11 53571094674091639 :=
  composite 2719 (by decide +kernel)
theorem item53594769067975339 : PrimeCert.Good 11 53594769067975339 :=
  composite 47 (by decide +kernel)
theorem item53628346864547683 : PrimeCert.Good 11 53628346864547683 :=
  composite 577 (by decide +kernel)
theorem item53678991820634539 : PrimeCert.Good 11 53678991820634539 :=
  composite 59 (by decide +kernel)
theorem item53737316883770479 : PrimeCert.Good 11 53737316883770479 :=
  composite 131 (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr26713 : Nat.Prime 26713 := 
  lucas 10 [2, 2, 2, 3, 3, 7, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr82793 : Nat.Prime 82793 := 
  lucas 3 [2, 2, 2, 79, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr79, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item53795565290825107 : PrimeCert.Good 11 53795565290825107 :=
  fun _ => ⟨7, by decide, by decide, success [83, 227, 1291, 26713, 82793] ⟨pr83, pr227, pr1291, pr26713, pr82793, trivial⟩ (by decide +kernel)⟩
theorem item53826716089545379 : PrimeCert.Good 11 53826716089545379 :=
  composite 281 (by decide +kernel)
theorem item53887046198523883 : PrimeCert.Good 11 53887046198523883 :=
  composite 37 (by decide +kernel)
theorem item53922147114428107 : PrimeCert.Good 11 53922147114428107 :=
  composite 407238487 (by decide +kernel)
theorem item53961215946722323 : PrimeCert.Good 11 53961215946722323 :=
  composite 120875819 (by decide +kernel)
theorem item53963570176369603 : PrimeCert.Good 11 53963570176369603 :=
  composite 1429 (by decide +kernel)
theorem item53967546188329831 : PrimeCert.Good 11 53967546188329831 :=
  composite 1114591 (by decide +kernel)
theorem item54043001362229083 : PrimeCert.Good 11 54043001362229083 :=
  composite 105767 (by decide +kernel)
theorem item54056507616810547 : PrimeCert.Good 11 54056507616810547 :=
  composite 37 (by decide +kernel)
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr23209 : Nat.Prime 23209 := 
  lucas 31 [2, 2, 2, 3, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr696271 : Nat.Prime 696271 := 
  lucas 6 [2, 3, 5, 23209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8355253 : Nat.Prime 8355253 := 
  lucas 2 [2, 2, 3, 696271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr696271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21656815777 : Nat.Prime 21656815777 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 8355253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr8355253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item54140978258527183 : PrimeCert.Good 11 54140978258527183 :=
  fun _ => ⟨8, by decide, by decide, success [3, 227, 3671, 21656815777] ⟨pr3, pr227, pr3671, pr21656815777, trivial⟩ (by decide +kernel)⟩
theorem item54331961841095227 : PrimeCert.Good 11 54331961841095227 :=
  composite 277 (by decide +kernel)
theorem item54386663982850483 : PrimeCert.Good 11 54386663982850483 :=
  composite 1873 (by decide +kernel)
theorem item54401850154736323 : PrimeCert.Good 11 54401850154736323 :=
  composite 9103 (by decide +kernel)
theorem item54471356510462539 : PrimeCert.Good 11 54471356510462539 :=
  composite 151 (by decide +kernel)
theorem item54631310158345579 : PrimeCert.Good 11 54631310158345579 :=
  composite 2683 (by decide +kernel)
theorem item54724586999655931 : PrimeCert.Good 11 54724586999655931 :=
  composite 563 (by decide +kernel)
theorem item54728110165270651 : PrimeCert.Good 11 54728110165270651 :=
  composite 71 (by decide +kernel)
theorem item54728786300155927 : PrimeCert.Good 11 54728786300155927 :=
  composite 73 (by decide +kernel)
theorem item54750289039910251 : PrimeCert.Good 11 54750289039910251 :=
  composite 3083 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr9491 : Nat.Prime 9491 := by norm_num
theorem pr3863 : Nat.Prime 3863 := by norm_num
theorem pr440383 : Nat.Prime 440383 := 
  lucas 3 [2, 3, 19, 3863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr3863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item54781960180582807 : PrimeCert.Good 11 54781960180582807 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 19, 107, 307, 9491, 440383] ⟨pr3, pr7, pr19, pr107, pr307, pr9491, pr440383, trivial⟩ (by decide +kernel)⟩
theorem item54907407164449123 : PrimeCert.Good 11 54907407164449123 :=
  composite 16871 (by decide +kernel)
theorem item54931395986353987 : PrimeCert.Good 11 54931395986353987 :=
  composite 14431 (by decide +kernel)
theorem item54983849729493931 : PrimeCert.Good 11 54983849729493931 :=
  composite 467 (by decide +kernel)
theorem item54989024741292751 : PrimeCert.Good 11 54989024741292751 :=
  composite 25243 (by decide +kernel)
theorem item55061797121767879 : PrimeCert.Good 11 55061797121767879 :=
  composite 227 (by decide +kernel)
theorem item55068407717322787 : PrimeCert.Good 11 55068407717322787 :=
  composite 80305013 (by decide +kernel)
theorem item55083863327633323 : PrimeCert.Good 11 55083863327633323 :=
  composite 10379179 (by decide +kernel)
theorem item55097955027425851 : PrimeCert.Good 11 55097955027425851 :=
  composite 63179 (by decide +kernel)
theorem item55125228622225939 : PrimeCert.Good 11 55125228622225939 :=
  composite 24631 (by decide +kernel)
theorem item55218295477950703 : PrimeCert.Good 11 55218295477950703 :=
  composite 7 (by decide +kernel)
theorem item55242613624583851 : PrimeCert.Good 11 55242613624583851 :=
  composite 2161 (by decide +kernel)
theorem item55279918425539851 : PrimeCert.Good 11 55279918425539851 :=
  composite 12911 (by decide +kernel)
theorem item55283105959238203 : PrimeCert.Good 11 55283105959238203 :=
  composite 84053 (by decide +kernel)
theorem item55286634488966323 : PrimeCert.Good 11 55286634488966323 :=
  composite 6701 (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr4421 : Nat.Prime 4421 := by norm_num
theorem pr132631 : Nat.Prime 132631 := 
  lucas 3 [2, 3, 5, 4421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr4421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr77463400813 : Nat.Prime 77463400813 := 
  lucas 5 [2, 2, 3, 7, 17, 409, 132631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr17, pr409, pr132631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1859121619513 : Nat.Prime 1859121619513 := 
  lucas 5 [2, 2, 2, 3, 77463400813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr77463400813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item55303290815653339 : PrimeCert.Good 11 55303290815653339 :=
  fun _ => ⟨7, by decide, by decide, success [151, 197, 1859121619513] ⟨pr151, pr197, pr1859121619513, trivial⟩ (by decide +kernel)⟩
theorem item55345976523410983 : PrimeCert.Good 11 55345976523410983 :=
  composite 43 (by decide +kernel)
theorem item55357421986658383 : PrimeCert.Good 11 55357421986658383 :=
  composite 67 (by decide +kernel)
theorem item55390990636376683 : PrimeCert.Good 11 55390990636376683 :=
  composite 47 (by decide +kernel)
theorem item55425355767460051 : PrimeCert.Good 11 55425355767460051 :=
  composite 223 (by decide +kernel)
theorem item55483256683507111 : PrimeCert.Good 11 55483256683507111 :=
  composite 27299 (by decide +kernel)
theorem item55568982137931907 : PrimeCert.Good 11 55568982137931907 :=
  composite 179 (by decide +kernel)
theorem item55580688791674351 : PrimeCert.Good 11 55580688791674351 :=
  composite 23 (by decide +kernel)
def entries : List ℕ := [51693383716935307, 51806595488505883, 51911064606099931, 51912744438972607, 51936247125791323, 51948137121807103, 51974349155975527, 52038137772891223, 52052160278062627, 52076425350989383, 52094620653129583, 52391404547522539, 52409254215310423, 52506695649976423, 52529942892994207, 52580577352539751, 52600507916872903, 52629294229272331, 52658656082882539, 52670947161475339, 52675374234325147, 52760566911890023, 52818861501541951, 52853546236584139, 52871648423861779, 52903776608280151, 52912279028143627, 52949870537450587, 52952508869349751, 52968631535631151, 52994857409286811, 53020641816415879, 53083521193639939, 53189851433711731, 53203701774247207, 53232312270305851, 53250671594761783, 53272169316643327, 53331224470464571, 53390749430981887, 53459476868496679, 53492498260879939, 53541298029455107, 53571094674091639, 53594769067975339, 53628346864547683, 53678991820634539, 53737316883770479, 53795565290825107, 53826716089545379, 53887046198523883, 53922147114428107, 53961215946722323, 53963570176369603, 53967546188329831, 54043001362229083, 54056507616810547, 54140978258527183, 54331961841095227, 54386663982850483, 54401850154736323, 54471356510462539, 54631310158345579, 54724586999655931, 54728110165270651, 54728786300155927, 54750289039910251, 54781960180582807, 54907407164449123, 54931395986353987, 54983849729493931, 54989024741292751, 55061797121767879, 55068407717322787, 55083863327633323, 55097955027425851, 55125228622225939, 55218295477950703, 55242613624583851, 55279918425539851, 55283105959238203, 55286634488966323, 55303290815653339, 55345976523410983, 55357421986658383, 55390990636376683, 55425355767460051, 55483256683507111, 55568982137931907, 55580688791674351]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item51693383716935307 (
  cons item51806595488505883 (
  cons item51911064606099931 (
  cons item51912744438972607 (
  cons item51936247125791323 (
  cons item51948137121807103 (
  cons item51974349155975527 (
  cons item52038137772891223 (
  cons item52052160278062627 (
  cons item52076425350989383 (
  cons item52094620653129583 (
  cons item52391404547522539 (
  cons item52409254215310423 (
  cons item52506695649976423 (
  cons item52529942892994207 (
  cons item52580577352539751 (
  cons item52600507916872903 (
  cons item52629294229272331 (
  cons item52658656082882539 (
  cons item52670947161475339 (
  cons item52675374234325147 (
  cons item52760566911890023 (
  cons item52818861501541951 (
  cons item52853546236584139 (
  cons item52871648423861779 (
  cons item52903776608280151 (
  cons item52912279028143627 (
  cons item52949870537450587 (
  cons item52952508869349751 (
  cons item52968631535631151 (
  cons item52994857409286811 (
  cons item53020641816415879 (
  cons item53083521193639939 (
  cons item53189851433711731 (
  cons item53203701774247207 (
  cons item53232312270305851 (
  cons item53250671594761783 (
  cons item53272169316643327 (
  cons item53331224470464571 (
  cons item53390749430981887 (
  cons item53459476868496679 (
  cons item53492498260879939 (
  cons item53541298029455107 (
  cons item53571094674091639 (
  cons item53594769067975339 (
  cons item53628346864547683 (
  cons item53678991820634539 (
  cons item53737316883770479 (
  cons item53795565290825107 (
  cons item53826716089545379 (
  cons item53887046198523883 (
  cons item53922147114428107 (
  cons item53961215946722323 (
  cons item53963570176369603 (
  cons item53967546188329831 (
  cons item54043001362229083 (
  cons item54056507616810547 (
  cons item54140978258527183 (
  cons item54331961841095227 (
  cons item54386663982850483 (
  cons item54401850154736323 (
  cons item54471356510462539 (
  cons item54631310158345579 (
  cons item54724586999655931 (
  cons item54728110165270651 (
  cons item54728786300155927 (
  cons item54750289039910251 (
  cons item54781960180582807 (
  cons item54907407164449123 (
  cons item54931395986353987 (
  cons item54983849729493931 (
  cons item54989024741292751 (
  cons item55061797121767879 (
  cons item55068407717322787 (
  cons item55083863327633323 (
  cons item55097955027425851 (
  cons item55125228622225939 (
  cons item55218295477950703 (
  cons item55242613624583851 (
  cons item55279918425539851 (
  cons item55283105959238203 (
  cons item55286634488966323 (
  cons item55303290815653339 (
  cons item55345976523410983 (
  cons item55357421986658383 (
  cons item55390990636376683 (
  cons item55425355767460051 (
  cons item55483256683507111 (
  cons item55568982137931907 (
  cons item55580688791674351 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b17
