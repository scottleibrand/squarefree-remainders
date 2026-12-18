import Basic
namespace Sieve.Rem7b36
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item114694249090407703 : PrimeCert.Good 11 114694249090407703 :=
  composite 37 (by decide +kernel)
theorem item114725367356264683 : PrimeCert.Good 11 114725367356264683 :=
  composite 53 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr34337 : Nat.Prime 34337 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr52973 : Nat.Prime 52973 := 
  lucas 2 [2, 2, 17, 19, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317839 : Nat.Prime 317839 := 
  lucas 11 [2, 3, 52973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr52973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272705863 : Nat.Prime 272705863 := 
  lucas 10 [2, 3, 11, 13, 317839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr317839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr38279628178493129 : Nat.Prime 38279628178493129 := 
  lucas 3 [2, 2, 2, 7, 73, 34337, 272705863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr73, pr34337, pr272705863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item114838884535479451 : PrimeCert.Good 11 114838884535479451 :=
  fun _ => ⟨6, by decide, by decide, success [3, 38279628178493129] ⟨pr3, pr38279628178493129, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2693 : Nat.Prime 2693 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr1162367132183 : Nat.Prime 1162367132183 := 
  lucas 5 [2, 107, 283, 2693, 7127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr283, pr2693, pr7127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62767825137883 : Nat.Prime 62767825137883 := 
  lucas 2 [2, 3, 3, 3, 1162367132183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1162367132183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376606950827299 : Nat.Prime 376606950827299 := 
  lucas 2 [2, 3, 62767825137883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr62767825137883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item114865120002326227 : PrimeCert.Good 11 114865120002326227 :=
  fun _ => ⟨5, by decide, by decide, success [5, 61, 376606950827299] ⟨pr5, pr61, pr376606950827299, trivial⟩ (by decide +kernel)⟩
theorem item114865989472162231 : PrimeCert.Good 11 114865989472162231 :=
  composite 18899 (by decide +kernel)
theorem item114888859591736491 : PrimeCert.Good 11 114888859591736491 :=
  composite 271 (by decide +kernel)
theorem item114908480709051751 : PrimeCert.Good 11 114908480709051751 :=
  composite 17 (by decide +kernel)
theorem item114952474605855751 : PrimeCert.Good 11 114952474605855751 :=
  composite 24753857 (by decide +kernel)
theorem item114952625693925307 : PrimeCert.Good 11 114952625693925307 :=
  composite 53 (by decide +kernel)
theorem item114970014707832979 : PrimeCert.Good 11 114970014707832979 :=
  composite 97 (by decide +kernel)
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr9643 : Nat.Prime 9643 := by norm_num
theorem pr6173 : Nat.Prime 6173 := by norm_num
theorem pr70360014499 : Nat.Prime 70360014499 := 
  lucas 3 [2, 3, 197, 6173, 9643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr197, pr6173, pr9643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19278643972727 : Nat.Prime 19278643972727 := 
  lucas 5 [2, 137, 70360014499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr70360014499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item114997111297316683 : PrimeCert.Good 11 114997111297316683 :=
  fun _ => ⟨7, by decide, by decide, success [5, 1193, 19278643972727] ⟨pr5, pr1193, pr19278643972727, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr3877 : Nat.Prime 3877 := by norm_num
theorem pr72817 : Nat.Prime 72817 := 
  lucas 5 [2, 2, 2, 2, 3, 37, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr37, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr81043 : Nat.Prime 81043 := 
  lucas 5 [2, 3, 13, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115014601153279951 : PrimeCert.Good 11 115014601153279951 :=
  fun _ => ⟨1, by decide, by decide, success [11, 457, 3877, 72817, 81043] ⟨pr11, pr457, pr3877, pr72817, pr81043, trivial⟩ (by decide +kernel)⟩
theorem item115082913008302351 : PrimeCert.Good 11 115082913008302351 :=
  composite 7 (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr525241 : Nat.Prime 525241 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr111869213 : Nat.Prime 111869213 := 
  lucas 2 [2, 2, 7, 13, 13, 47, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr13, pr47, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115107504421147351 : PrimeCert.Good 11 115107504421147351 :=
  fun _ => ⟨2, by decide, by decide, success [3, 653, 525241, 111869213] ⟨pr3, pr653, pr525241, pr111869213, trivial⟩ (by decide +kernel)⟩
theorem item115200093894950527 : PrimeCert.Good 11 115200093894950527 :=
  composite 29 (by decide +kernel)
theorem item115213805127780703 : PrimeCert.Good 11 115213805127780703 :=
  composite 51637 (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr57417457 : Nat.Prime 57417457 := 
  lucas 7 [2, 2, 2, 2, 3, 31, 47, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr31, pr47, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7789 : Nat.Prime 7789 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr128831 : Nat.Prime 128831 := 
  lucas 17 [2, 5, 13, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2006929319 : Nat.Prime 2006929319 := 
  lucas 13 [2, 7789, 128831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7789, pr128831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115232777875723831 : PrimeCert.Good 11 115232777875723831 :=
  fun _ => ⟨11, by decide, by decide, success [57417457, 2006929319] ⟨pr57417457, pr2006929319, trivial⟩ (by decide +kernel)⟩
theorem item115297295650558603 : PrimeCert.Good 11 115297295650558603 :=
  composite 12659 (by decide +kernel)
theorem item115333698755609107 : PrimeCert.Good 11 115333698755609107 :=
  composite 380837 (by decide +kernel)
theorem item115336501797459139 : PrimeCert.Good 11 115336501797459139 :=
  composite 31 (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr15731329 : Nat.Prime 15731329 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 71, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr71, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr122300201 : Nat.Prime 122300201 := 
  lucas 3 [2, 2, 2, 5, 5, 11, 23, 2417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr11, pr23, pr2417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38478893973942581 : Nat.Prime 38478893973942581 := 
  lucas 2 [2, 2, 5, 15731329, 122300201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr15731329, pr122300201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115436681921827807 : PrimeCert.Good 11 115436681921827807 :=
  fun _ => ⟨6, by decide, by decide, success [3, 38478893973942581] ⟨pr3, pr38478893973942581, trivial⟩ (by decide +kernel)⟩
theorem item115460047688394427 : PrimeCert.Good 11 115460047688394427 :=
  composite 47 (by decide +kernel)
theorem item115616031946185751 : PrimeCert.Good 11 115616031946185751 :=
  composite 278388041 (by decide +kernel)
theorem item115663873407853723 : PrimeCert.Good 11 115663873407853723 :=
  composite 1217 (by decide +kernel)
theorem item115684518671677339 : PrimeCert.Good 11 115684518671677339 :=
  composite 33996019 (by decide +kernel)
theorem pr9397 : Nat.Prime 9397 := by norm_num
theorem pr53281 : Nat.Prime 53281 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17156483 : Nat.Prime 17156483 := 
  lucas 2 [2, 7, 23, 53281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr53281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr205877797 : Nat.Prime 205877797 := 
  lucas 2 [2, 2, 3, 17156483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17156483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9470378663 : Nat.Prime 9470378663 := 
  lucas 5 [2, 23, 205877797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr205877797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587163477107 : Nat.Prime 587163477107 := 
  lucas 2 [2, 31, 9470378663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr9470378663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115869079081864123 : PrimeCert.Good 11 115869079081864123 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 9397, 587163477107] ⟨pr3, pr7, pr9397, pr587163477107, trivial⟩ (by decide +kernel)⟩
theorem item115985765839612831 : PrimeCert.Good 11 115985765839612831 :=
  composite 301141 (by decide +kernel)
theorem item116074736966022307 : PrimeCert.Good 11 116074736966022307 :=
  composite 11 (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr15443 : Nat.Prime 15443 := 
  lucas 2 [2, 7, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17623 : Nat.Prime 17623 := 
  lucas 3 [2, 3, 3, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr490267 : Nat.Prime 490267 := 
  lucas 2 [2, 3, 3, 3, 7, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr426532291 : Nat.Prime 426532291 := 
  lucas 2 [2, 3, 5, 29, 490267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr490267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item116081611368376831 : PrimeCert.Good 11 116081611368376831 :=
  fun _ => ⟨5, by decide, by decide, success [15443, 17623, 426532291] ⟨pr15443, pr17623, pr426532291, trivial⟩ (by decide +kernel)⟩
theorem item116172343639378303 : PrimeCert.Good 11 116172343639378303 :=
  composite 89 (by decide +kernel)
theorem item116193299087033827 : PrimeCert.Good 11 116193299087033827 :=
  composite 43 (by decide +kernel)
theorem item116282004020088523 : PrimeCert.Good 11 116282004020088523 :=
  composite 17 (by decide +kernel)
theorem item116289105382022731 : PrimeCert.Good 11 116289105382022731 :=
  composite 61 (by decide +kernel)
theorem item116318494189155787 : PrimeCert.Good 11 116318494189155787 :=
  composite 293 (by decide +kernel)
theorem item116338306719093127 : PrimeCert.Good 11 116338306719093127 :=
  composite 61 (by decide +kernel)
theorem item116411429493699523 : PrimeCert.Good 11 116411429493699523 :=
  composite 151 (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr64781 : Nat.Prime 64781 := 
  lucas 2 [2, 2, 5, 41, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4001 : Nat.Prime 4001 := by norm_num
theorem pr128033 : Nat.Prime 128033 := 
  lucas 3 [2, 2, 2, 2, 2, 4001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr4001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr768199 : Nat.Prime 768199 := 
  lucas 17 [2, 3, 128033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr128033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr779899 : Nat.Prime 779899 := 
  lucas 3 [2, 3, 7, 31, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item116434317936536107 : PrimeCert.Good 11 116434317936536107 :=
  fun _ => ⟨6, by decide, by decide, success [3, 64781, 768199, 779899] ⟨pr3, pr64781, pr768199, pr779899, trivial⟩ (by decide +kernel)⟩
theorem item116449850667753187 : PrimeCert.Good 11 116449850667753187 :=
  composite 13 (by decide +kernel)
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr5073877 : Nat.Prime 5073877 := 
  lucas 2 [2, 2, 3, 3, 97, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr97, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7747657962691 : Nat.Prime 7747657962691 := 
  lucas 3 [2, 3, 5, 23, 2213, 5073877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr2213, pr5073877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item116470542153133807 : PrimeCert.Good 11 116470542153133807 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5011, 7747657962691] ⟨pr3, pr5011, pr7747657962691, trivial⟩ (by decide +kernel)⟩
theorem item116512030712359879 : PrimeCert.Good 11 116512030712359879 :=
  composite 22483 (by decide +kernel)
theorem item116561474400166027 : PrimeCert.Good 11 116561474400166027 :=
  composite 269 (by decide +kernel)
theorem item116591304176617327 : PrimeCert.Good 11 116591304176617327 :=
  composite 730727 (by decide +kernel)
theorem item116714757148416403 : PrimeCert.Good 11 116714757148416403 :=
  composite 223 (by decide +kernel)
theorem item116782934855539327 : PrimeCert.Good 11 116782934855539327 :=
  composite 73 (by decide +kernel)
theorem item116833514015243923 : PrimeCert.Good 11 116833514015243923 :=
  composite 68489 (by decide +kernel)
theorem item116850334564978351 : PrimeCert.Good 11 116850334564978351 :=
  composite 19121 (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr74561 : Nat.Prime 74561 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr231735589 : Nat.Prime 231735589 := 
  lucas 6 [2, 2, 3, 7, 37, 74561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr37, pr74561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr225160786868893 : Nat.Prime 225160786868893 := 
  lucas 2 [2, 2, 3, 7, 43, 269, 231735589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr43, pr269, pr231735589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item116858448384955531 : PrimeCert.Good 11 116858448384955531 :=
  fun _ => ⟨6, by decide, by decide, success [3, 173, 225160786868893] ⟨pr3, pr173, pr225160786868893, trivial⟩ (by decide +kernel)⟩
theorem item116869815951873307 : PrimeCert.Good 11 116869815951873307 :=
  composite 101 (by decide +kernel)
theorem item116889009880173127 : PrimeCert.Good 11 116889009880173127 :=
  composite 193 (by decide +kernel)
theorem item116994818927560039 : PrimeCert.Good 11 116994818927560039 :=
  composite 41 (by decide +kernel)
theorem pr78889 : Nat.Prime 78889 := 
  lucas 11 [2, 2, 2, 3, 19, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4102229 : Nat.Prime 4102229 := 
  lucas 3 [2, 2, 13, 78889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr78889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr28526088301 : Nat.Prime 28526088301 := 
  lucas 2 [2, 2, 3, 5, 5, 167, 439, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr167, pr439, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item117020546684922931 : PrimeCert.Good 11 117020546684922931 :=
  fun _ => ⟨1, by decide, by decide, success [4102229, 28526088301] ⟨pr4102229, pr28526088301, trivial⟩ (by decide +kernel)⟩
theorem item117047907635586631 : PrimeCert.Good 11 117047907635586631 :=
  composite 11 (by decide +kernel)
theorem item117059377400982151 : PrimeCert.Good 11 117059377400982151 :=
  composite 859 (by decide +kernel)
theorem item117070125554347603 : PrimeCert.Good 11 117070125554347603 :=
  composite 11 (by decide +kernel)
theorem item117102809657654323 : PrimeCert.Good 11 117102809657654323 :=
  composite 168807763 (by decide +kernel)
theorem item117138577351205383 : PrimeCert.Good 11 117138577351205383 :=
  composite 20771 (by decide +kernel)
theorem item117196428856611031 : PrimeCert.Good 11 117196428856611031 :=
  composite 1777 (by decide +kernel)
theorem item117248282024789203 : PrimeCert.Good 11 117248282024789203 :=
  composite 53611 (by decide +kernel)
theorem item117353107833204931 : PrimeCert.Good 11 117353107833204931 :=
  composite 643 (by decide +kernel)
theorem item117362861291257639 : PrimeCert.Good 11 117362861291257639 :=
  composite 241 (by decide +kernel)
theorem item117457432213767703 : PrimeCert.Good 11 117457432213767703 :=
  composite 95421961 (by decide +kernel)
theorem item117615286548356479 : PrimeCert.Good 11 117615286548356479 :=
  composite 20477 (by decide +kernel)
theorem item117693003039173431 : PrimeCert.Good 11 117693003039173431 :=
  composite 100169 (by decide +kernel)
theorem item117694766845415131 : PrimeCert.Good 11 117694766845415131 :=
  composite 10333 (by decide +kernel)
theorem item117707507720976139 : PrimeCert.Good 11 117707507720976139 :=
  composite 1181 (by decide +kernel)
theorem item117708278625542851 : PrimeCert.Good 11 117708278625542851 :=
  composite 47 (by decide +kernel)
theorem item117855442368101131 : PrimeCert.Good 11 117855442368101131 :=
  composite 197 (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr19751 : Nat.Prime 19751 := 
  lucas 7 [2, 5, 5, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr355519 : Nat.Prime 355519 := 
  lucas 3 [2, 3, 3, 19751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr15193 : Nat.Prime 15193 := 
  lucas 5 [2, 2, 2, 3, 3, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60773 : Nat.Prime 60773 := 
  lucas 2 [2, 2, 15193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160197629 : Nat.Prime 160197629 := 
  lucas 2 [2, 2, 659, 60773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr659, pr60773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item117950286090278023 : PrimeCert.Good 11 117950286090278023 :=
  fun _ => ⟨1, by decide, by decide, success [19, 109, 355519, 160197629] ⟨pr19, pr109, pr355519, pr160197629, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [114694249090407703, 114725367356264683, 114838884535479451, 114865120002326227, 114865989472162231, 114888859591736491, 114908480709051751, 114952474605855751, 114952625693925307, 114970014707832979, 114997111297316683, 115014601153279951, 115082913008302351, 115107504421147351, 115200093894950527, 115213805127780703, 115232777875723831, 115297295650558603, 115333698755609107, 115336501797459139, 115436681921827807, 115460047688394427, 115616031946185751, 115663873407853723, 115684518671677339, 115869079081864123, 115985765839612831, 116074736966022307, 116081611368376831, 116172343639378303, 116193299087033827, 116282004020088523, 116289105382022731, 116318494189155787, 116338306719093127, 116411429493699523, 116434317936536107, 116449850667753187, 116470542153133807, 116512030712359879, 116561474400166027, 116591304176617327, 116714757148416403, 116782934855539327, 116833514015243923, 116850334564978351, 116858448384955531, 116869815951873307, 116889009880173127, 116994818927560039, 117020546684922931, 117047907635586631, 117059377400982151, 117070125554347603, 117102809657654323, 117138577351205383, 117196428856611031, 117248282024789203, 117353107833204931, 117362861291257639, 117457432213767703, 117615286548356479, 117693003039173431, 117694766845415131, 117707507720976139, 117708278625542851, 117855442368101131, 117950286090278023]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item114694249090407703 (
  cons item114725367356264683 (
  cons item114838884535479451 (
  cons item114865120002326227 (
  cons item114865989472162231 (
  cons item114888859591736491 (
  cons item114908480709051751 (
  cons item114952474605855751 (
  cons item114952625693925307 (
  cons item114970014707832979 (
  cons item114997111297316683 (
  cons item115014601153279951 (
  cons item115082913008302351 (
  cons item115107504421147351 (
  cons item115200093894950527 (
  cons item115213805127780703 (
  cons item115232777875723831 (
  cons item115297295650558603 (
  cons item115333698755609107 (
  cons item115336501797459139 (
  cons item115436681921827807 (
  cons item115460047688394427 (
  cons item115616031946185751 (
  cons item115663873407853723 (
  cons item115684518671677339 (
  cons item115869079081864123 (
  cons item115985765839612831 (
  cons item116074736966022307 (
  cons item116081611368376831 (
  cons item116172343639378303 (
  cons item116193299087033827 (
  cons item116282004020088523 (
  cons item116289105382022731 (
  cons item116318494189155787 (
  cons item116338306719093127 (
  cons item116411429493699523 (
  cons item116434317936536107 (
  cons item116449850667753187 (
  cons item116470542153133807 (
  cons item116512030712359879 (
  cons item116561474400166027 (
  cons item116591304176617327 (
  cons item116714757148416403 (
  cons item116782934855539327 (
  cons item116833514015243923 (
  cons item116850334564978351 (
  cons item116858448384955531 (
  cons item116869815951873307 (
  cons item116889009880173127 (
  cons item116994818927560039 (
  cons item117020546684922931 (
  cons item117047907635586631 (
  cons item117059377400982151 (
  cons item117070125554347603 (
  cons item117102809657654323 (
  cons item117138577351205383 (
  cons item117196428856611031 (
  cons item117248282024789203 (
  cons item117353107833204931 (
  cons item117362861291257639 (
  cons item117457432213767703 (
  cons item117615286548356479 (
  cons item117693003039173431 (
  cons item117694766845415131 (
  cons item117707507720976139 (
  cons item117708278625542851 (
  cons item117855442368101131 (
  cons item117950286090278023 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b36
