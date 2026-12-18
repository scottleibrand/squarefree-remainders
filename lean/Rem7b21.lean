import Basic
namespace Sieve.Rem7b21
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3911 : Nat.Prime 3911 := by norm_num
theorem pr46933 : Nat.Prime 46933 := 
  lucas 2 [2, 2, 3, 3911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5350363 : Nat.Prime 5350363 := 
  lucas 2 [2, 3, 19, 46933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr46933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr5381 : Nat.Prime 5381 := by norm_num
theorem pr107621 : Nat.Prime 107621 := 
  lucas 2 [2, 2, 5, 5381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645727 : Nat.Prime 645727 := 
  lucas 3 [2, 3, 107621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25829081 : Nat.Prime 25829081 := 
  lucas 3 [2, 2, 2, 5, 645727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr645727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item64813435914703039 : PrimeCert.Good 11 64813435914703039 :=
  fun _ => ⟨5, by decide, by decide, success [7, 67, 5350363, 25829081] ⟨pr7, pr67, pr5350363, pr25829081, trivial⟩ (by decide +kernel)⟩
theorem item64891928333267827 : PrimeCert.Good 11 64891928333267827 :=
  composite 11 (by decide +kernel)
theorem item64959433132506487 : PrimeCert.Good 11 64959433132506487 :=
  composite 6931997 (by decide +kernel)
theorem item64983512564029627 : PrimeCert.Good 11 64983512564029627 :=
  composite 19 (by decide +kernel)
theorem item65016055461295051 : PrimeCert.Good 11 65016055461295051 :=
  composite 12241 (by decide +kernel)
theorem item65085043677776179 : PrimeCert.Good 11 65085043677776179 :=
  composite 211 (by decide +kernel)
theorem item65112662410000783 : PrimeCert.Good 11 65112662410000783 :=
  composite 281243 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr50821 : Nat.Prime 50821 := 
  lucas 2 [2, 2, 3, 5, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3354187 : Nat.Prime 3354187 := 
  lucas 2 [2, 3, 11, 50821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr50821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2233888543 : Nat.Prime 2233888543 := 
  lucas 3 [2, 3, 3, 37, 3354187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr3354187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr656763231643 : Nat.Prime 656763231643 := 
  lucas 2 [2, 3, 7, 7, 2233888543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr2233888543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65148942289290703 : PrimeCert.Good 11 65148942289290703 :=
  fun _ => ⟨5, by decide, by decide, success [7, 37, 383, 656763231643] ⟨pr7, pr37, pr383, pr656763231643, trivial⟩ (by decide +kernel)⟩
theorem item65175778760170579 : PrimeCert.Good 11 65175778760170579 :=
  composite 1765861 (by decide +kernel)
theorem item65196915213691087 : PrimeCert.Good 11 65196915213691087 :=
  composite 233 (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr1447487 : Nat.Prime 1447487 := 
  lucas 5 [2, 151, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6261828763 : Nat.Prime 6261828763 := 
  lucas 2 [2, 3, 7, 103, 1447487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr103, pr1447487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25047315053 : Nat.Prime 25047315053 := 
  lucas 2 [2, 2, 6261828763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6261828763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50094630107 : Nat.Prime 50094630107 := 
  lucas 2 [2, 25047315053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25047315053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65261781264496391 : Nat.Prime 65261781264496391 := 
  lucas 7 [2, 5, 7, 37, 503, 50094630107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr37, pr503, pr50094630107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65261781264496903 : PrimeCert.Good 11 65261781264496903 :=
  fun _ => ⟨9, by decide, by decide, success [65261781264496391] ⟨pr65261781264496391, trivial⟩ (by decide +kernel)⟩
theorem item65267516774566879 : PrimeCert.Good 11 65267516774566879 :=
  composite 1493 (by decide +kernel)
theorem item65292583056702703 : PrimeCert.Good 11 65292583056702703 :=
  composite 13 (by decide +kernel)
theorem item65303826069942727 : PrimeCert.Good 11 65303826069942727 :=
  composite 1597 (by decide +kernel)
theorem item65401776184963723 : PrimeCert.Good 11 65401776184963723 :=
  composite 1047961 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr4882363 : Nat.Prime 4882363 := 
  lucas 2 [2, 3, 41, 89, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr89, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19529453 : Nat.Prime 19529453 := 
  lucas 2 [2, 2, 4882363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4882363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr14529913033 : Nat.Prime 14529913033 := 
  lucas 5 [2, 2, 2, 3, 31, 19529453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr19529453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr12511 : Nat.Prime 12511 := 
  lucas 3 [2, 3, 3, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13088429420822137 : Nat.Prime 13088429420822137 := 
  lucas 13 [2, 2, 2, 3, 3, 12511, 14529913033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr12511, pr14529913033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65442147104110687 : PrimeCert.Good 11 65442147104110687 :=
  fun _ => ⟨1, by decide, by decide, success [5, 13088429420822137] ⟨pr5, pr13088429420822137, trivial⟩ (by decide +kernel)⟩
theorem item65465198565864631 : PrimeCert.Good 11 65465198565864631 :=
  composite 3681371 (by decide +kernel)
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1271749 : Nat.Prime 1271749 := 
  lucas 2 [2, 2, 3, 131, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr131, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr286052341 : Nat.Prime 286052341 := 
  lucas 6 [2, 2, 3, 5, 7, 43, 47, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr43, pr47, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21827206716864541 : Nat.Prime 21827206716864541 := 
  lucas 2 [2, 2, 3, 5, 1271749, 286052341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1271749, pr286052341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65481620150593879 : PrimeCert.Good 11 65481620150593879 :=
  fun _ => ⟨8, by decide, by decide, success [3, 21827206716864541] ⟨pr3, pr21827206716864541, trivial⟩ (by decide +kernel)⟩
theorem item65514048705072151 : PrimeCert.Good 11 65514048705072151 :=
  composite 2143 (by decide +kernel)
theorem item65529639221023987 : PrimeCert.Good 11 65529639221023987 :=
  composite 431 (by decide +kernel)
theorem item65565190315193227 : PrimeCert.Good 11 65565190315193227 :=
  composite 317 (by decide +kernel)
theorem item65572011582163423 : PrimeCert.Good 11 65572011582163423 :=
  composite 3571 (by decide +kernel)
theorem item65608590816680227 : PrimeCert.Good 11 65608590816680227 :=
  composite 2251 (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr14779 : Nat.Prime 14779 := 
  lucas 3 [2, 3, 3, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr78180911 : Nat.Prime 78180911 := 
  lucas 7 [2, 5, 23, 23, 14779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr23, pr14779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr13877 : Nat.Prime 13877 := 
  lucas 2 [2, 2, 3469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1998289 : Nat.Prime 1998289 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 13877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19982891 : Nat.Prime 19982891 := 
  lucas 2 [2, 5, 1998289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1998289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119897347 : Nat.Prime 119897347 := 
  lucas 2 [2, 3, 19982891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19982891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65615786704602331 : PrimeCert.Good 11 65615786704602331 :=
  fun _ => ⟨9, by decide, by decide, success [7, 78180911, 119897347] ⟨pr7, pr78180911, pr119897347, trivial⟩ (by decide +kernel)⟩
theorem item65627598543948583 : PrimeCert.Good 11 65627598543948583 :=
  composite 1301 (by decide +kernel)
theorem item65641046693057107 : PrimeCert.Good 11 65641046693057107 :=
  composite 2879 (by decide +kernel)
theorem item65743673207364979 : PrimeCert.Good 11 65743673207364979 :=
  composite 103 (by decide +kernel)
theorem item65751923808455623 : PrimeCert.Good 11 65751923808455623 :=
  composite 16729 (by decide +kernel)
theorem item65793295127743423 : PrimeCert.Good 11 65793295127743423 :=
  composite 1327 (by decide +kernel)
theorem item65859662046749407 : PrimeCert.Good 11 65859662046749407 :=
  composite 31 (by decide +kernel)
theorem item65887164490207831 : PrimeCert.Good 11 65887164490207831 :=
  composite 701 (by decide +kernel)
theorem item65898220027838839 : PrimeCert.Good 11 65898220027838839 :=
  composite 83 (by decide +kernel)
theorem item65949080043217183 : PrimeCert.Good 11 65949080043217183 :=
  composite 6067 (by decide +kernel)
theorem pr6011 : Nat.Prime 6011 := by norm_num
theorem pr36067 : Nat.Prime 36067 := 
  lucas 5 [2, 3, 6011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr30773 : Nat.Prime 30773 := 
  lucas 3 [2, 2, 7, 7, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr430823 : Nat.Prime 430823 := 
  lucas 5 [2, 7, 30773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr30773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr861647 : Nat.Prime 861647 := 
  lucas 5 [2, 430823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr430823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr261318578867 : Nat.Prime 261318578867 := 
  lucas 5 [2, 19, 23, 347, 861647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr23, pr347, pr861647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65974840287972631 : PrimeCert.Good 11 65974840287972631 :=
  fun _ => ⟨3, by decide, by decide, success [7, 36067, 261318578867] ⟨pr7, pr36067, pr261318578867, trivial⟩ (by decide +kernel)⟩
theorem item65986205701006879 : PrimeCert.Good 11 65986205701006879 :=
  composite 5250743 (by decide +kernel)
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr56179 : Nat.Prime 56179 := 
  lucas 3 [2, 3, 3, 3121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224717 : Nat.Prime 224717 := 
  lucas 2 [2, 2, 56179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr56179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6271 : Nat.Prime 6271 := by norm_num
theorem pr288467 : Nat.Prime 288467 := 
  lucas 2 [2, 23, 6271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr6271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr219232870153499 : Nat.Prime 219232870153499 := 
  lucas 2 [2, 19, 89, 224717, 288467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr89, pr224717, pr288467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item65989093916203207 : PrimeCert.Good 11 65989093916203207 :=
  fun _ => ⟨3, by decide, by decide, success [7, 43, 219232870153499] ⟨pr7, pr43, pr219232870153499, trivial⟩ (by decide +kernel)⟩
theorem item65993274289768723 : PrimeCert.Good 11 65993274289768723 :=
  composite 103 (by decide +kernel)
theorem item66011528981382811 : PrimeCert.Good 11 66011528981382811 :=
  composite 12086981 (by decide +kernel)
theorem item66015612373635583 : PrimeCert.Good 11 66015612373635583 :=
  composite 2089 (by decide +kernel)
theorem item66045101646135607 : PrimeCert.Good 11 66045101646135607 :=
  composite 12107 (by decide +kernel)
theorem item66074160893269687 : PrimeCert.Good 11 66074160893269687 :=
  composite 1933 (by decide +kernel)
theorem item66106481794272187 : PrimeCert.Good 11 66106481794272187 :=
  composite 29 (by decide +kernel)
theorem item66142230654526639 : PrimeCert.Good 11 66142230654526639 :=
  composite 37 (by decide +kernel)
theorem item66144623830333351 : PrimeCert.Good 11 66144623830333351 :=
  composite 41 (by decide +kernel)
theorem item66173501870923435 : PrimeCert.Good 11 66173501870923435 :=
  composite 5 (by decide +kernel)
theorem item66385776114707407 : PrimeCert.Good 11 66385776114707407 :=
  composite 109 (by decide +kernel)
theorem item66386247503314687 : PrimeCert.Good 11 66386247503314687 :=
  composite 13 (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr276019 : Nat.Prime 276019 := 
  lucas 2 [2, 3, 179, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr179, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr56307877 : Nat.Prime 56307877 := 
  lucas 2 [2, 2, 3, 17, 276019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr276019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item66567882513268483 : PrimeCert.Good 11 66567882513268483 :=
  fun _ => ⟨7, by decide, by decide, success [5, 263, 491, 1831, 56307877] ⟨pr5, pr263, pr491, pr1831, pr56307877, trivial⟩ (by decide +kernel)⟩
theorem item66720351171427207 : PrimeCert.Good 11 66720351171427207 :=
  composite 293 (by decide +kernel)
theorem item66726498132995731 : PrimeCert.Good 11 66726498132995731 :=
  composite 588849293 (by decide +kernel)
theorem item66817327424266231 : PrimeCert.Good 11 66817327424266231 :=
  composite 2417 (by decide +kernel)
theorem item66837469793700103 : PrimeCert.Good 11 66837469793700103 :=
  composite 227 (by decide +kernel)
theorem item66848163580416607 : PrimeCert.Good 11 66848163580416607 :=
  composite 29 (by decide +kernel)
theorem item66897583862149987 : PrimeCert.Good 11 66897583862149987 :=
  composite 41 (by decide +kernel)
theorem item66930205188471451 : PrimeCert.Good 11 66930205188471451 :=
  composite 4523 (by decide +kernel)
theorem item66964976759409523 : PrimeCert.Good 11 66964976759409523 :=
  composite 20021 (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr10993 : Nat.Prime 10993 := 
  lucas 7 [2, 2, 2, 2, 3, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143243 : Nat.Prime 143243 := 
  lucas 5 [2, 11, 17, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8532985511 : Nat.Prime 8532985511 := 
  lucas 7 [2, 5, 7, 23, 37, 143243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr23, pr37, pr143243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17065971023 : Nat.Prime 17065971023 := 
  lucas 5 [2, 8532985511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8532985511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item66975420345734779 : PrimeCert.Good 11 66975420345734779 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 17, 10993, 17065971023] ⟨pr3, pr7, pr17, pr10993, pr17065971023, trivial⟩ (by decide +kernel)⟩
theorem item66999799503880531 : PrimeCert.Good 11 66999799503880531 :=
  composite 211 (by decide +kernel)
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr146749 : Nat.Prime 146749 := 
  lucas 2 [2, 2, 3, 7, 1747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr291253 : Nat.Prime 291253 := 
  lucas 5 [2, 2, 3, 13, 1867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67184329194856339 : PrimeCert.Good 11 67184329194856339 :=
  fun _ => ⟨9, by decide, by decide, success [1229, 1279, 146749, 291253] ⟨pr1229, pr1279, pr146749, pr291253, trivial⟩ (by decide +kernel)⟩
theorem item67198977233054251 : PrimeCert.Good 11 67198977233054251 :=
  composite 13 (by decide +kernel)
theorem item67287677358412627 : PrimeCert.Good 11 67287677358412627 :=
  composite 43063 (by decide +kernel)
theorem item67311341324055151 : PrimeCert.Good 11 67311341324055151 :=
  composite 144139 (by decide +kernel)
theorem item67348800742730011 : PrimeCert.Good 11 67348800742730011 :=
  composite 2011 (by decide +kernel)
theorem item67357934294060923 : PrimeCert.Good 11 67357934294060923 :=
  composite 47 (by decide +kernel)
theorem item67384520819974807 : PrimeCert.Good 11 67384520819974807 :=
  composite 2287 (by decide +kernel)
theorem item67390723166457931 : PrimeCert.Good 11 67390723166457931 :=
  composite 269 (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr178921 : Nat.Prime 178921 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 7, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr6697939 : Nat.Prime 6697939 := 
  lucas 2 [2, 3, 13, 43, 1997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr43, pr1997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75351813751 : Nat.Prime 75351813751 := 
  lucas 6 [2, 3, 3, 5, 5, 5, 5, 6697939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr5, pr6697939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67410109340713483 : PrimeCert.Good 11 67410109340713483 :=
  fun _ => ⟨7, by decide, by decide, success [5, 178921, 75351813751] ⟨pr5, pr178921, pr75351813751, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1004303 : Nat.Prime 1004303 := 
  lucas 10 [2, 13, 19, 19, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr19, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr41745551 : Nat.Prime 41745551 := 
  lucas 11 [2, 5, 5, 7, 7, 11, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr7, pr11, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr333964409 : Nat.Prime 333964409 := 
  lucas 3 [2, 2, 2, 41745551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41745551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67415693028237331 : PrimeCert.Good 11 67415693028237331 :=
  fun _ => ⟨2, by decide, by decide, success [3, 67, 1004303, 333964409] ⟨pr3, pr67, pr1004303, pr333964409, trivial⟩ (by decide +kernel)⟩
theorem pr9059 : Nat.Prime 9059 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr264113 : Nat.Prime 264113 := 
  lucas 3 [2, 2, 2, 2, 17, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3697583 : Nat.Prime 3697583 := 
  lucas 5 [2, 7, 264113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr264113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr1488476826983 : Nat.Prime 1488476826983 := 
  lucas 5 [2, 431, 467, 3697583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr431, pr467, pr3697583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67420557878194987 : PrimeCert.Good 11 67420557878194987 :=
  fun _ => ⟨1, by decide, by decide, success [5, 9059, 1488476826983] ⟨pr5, pr9059, pr1488476826983, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [64813435914703039, 64891928333267827, 64959433132506487, 64983512564029627, 65016055461295051, 65085043677776179, 65112662410000783, 65148942289290703, 65175778760170579, 65196915213691087, 65261781264496903, 65267516774566879, 65292583056702703, 65303826069942727, 65401776184963723, 65442147104110687, 65465198565864631, 65481620150593879, 65514048705072151, 65529639221023987, 65565190315193227, 65572011582163423, 65608590816680227, 65615786704602331, 65627598543948583, 65641046693057107, 65743673207364979, 65751923808455623, 65793295127743423, 65859662046749407, 65887164490207831, 65898220027838839, 65949080043217183, 65974840287972631, 65986205701006879, 65989093916203207, 65993274289768723, 66011528981382811, 66015612373635583, 66045101646135607, 66074160893269687, 66106481794272187, 66142230654526639, 66144623830333351, 66173501870923435, 66385776114707407, 66386247503314687, 66567882513268483, 66720351171427207, 66726498132995731, 66817327424266231, 66837469793700103, 66848163580416607, 66897583862149987, 66930205188471451, 66964976759409523, 66975420345734779, 66999799503880531, 67184329194856339, 67198977233054251, 67287677358412627, 67311341324055151, 67348800742730011, 67357934294060923, 67384520819974807, 67390723166457931, 67410109340713483, 67415693028237331, 67420557878194987]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item64813435914703039 (
  cons item64891928333267827 (
  cons item64959433132506487 (
  cons item64983512564029627 (
  cons item65016055461295051 (
  cons item65085043677776179 (
  cons item65112662410000783 (
  cons item65148942289290703 (
  cons item65175778760170579 (
  cons item65196915213691087 (
  cons item65261781264496903 (
  cons item65267516774566879 (
  cons item65292583056702703 (
  cons item65303826069942727 (
  cons item65401776184963723 (
  cons item65442147104110687 (
  cons item65465198565864631 (
  cons item65481620150593879 (
  cons item65514048705072151 (
  cons item65529639221023987 (
  cons item65565190315193227 (
  cons item65572011582163423 (
  cons item65608590816680227 (
  cons item65615786704602331 (
  cons item65627598543948583 (
  cons item65641046693057107 (
  cons item65743673207364979 (
  cons item65751923808455623 (
  cons item65793295127743423 (
  cons item65859662046749407 (
  cons item65887164490207831 (
  cons item65898220027838839 (
  cons item65949080043217183 (
  cons item65974840287972631 (
  cons item65986205701006879 (
  cons item65989093916203207 (
  cons item65993274289768723 (
  cons item66011528981382811 (
  cons item66015612373635583 (
  cons item66045101646135607 (
  cons item66074160893269687 (
  cons item66106481794272187 (
  cons item66142230654526639 (
  cons item66144623830333351 (
  cons item66173501870923435 (
  cons item66385776114707407 (
  cons item66386247503314687 (
  cons item66567882513268483 (
  cons item66720351171427207 (
  cons item66726498132995731 (
  cons item66817327424266231 (
  cons item66837469793700103 (
  cons item66848163580416607 (
  cons item66897583862149987 (
  cons item66930205188471451 (
  cons item66964976759409523 (
  cons item66975420345734779 (
  cons item66999799503880531 (
  cons item67184329194856339 (
  cons item67198977233054251 (
  cons item67287677358412627 (
  cons item67311341324055151 (
  cons item67348800742730011 (
  cons item67357934294060923 (
  cons item67384520819974807 (
  cons item67390723166457931 (
  cons item67410109340713483 (
  cons item67415693028237331 (
  cons item67420557878194987 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b21
