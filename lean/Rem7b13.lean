import Basic
namespace Sieve.Rem7b13
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item40610200175901007 : PrimeCert.Good 11 40610200175901007 :=
  composite 29 (by decide +kernel)
theorem item40646320210024783 : PrimeCert.Good 11 40646320210024783 :=
  composite 17 (by decide +kernel)
theorem item40651695682300483 : PrimeCert.Good 11 40651695682300483 :=
  composite 11 (by decide +kernel)
theorem item40688302960653307 : PrimeCert.Good 11 40688302960653307 :=
  composite 1052150573 (by decide +kernel)
theorem item40708640192427979 : PrimeCert.Good 11 40708640192427979 :=
  composite 47 (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr63853 : Nat.Prime 63853 := 
  lucas 2 [2, 2, 3, 17, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr766237 : Nat.Prime 766237 := 
  lucas 2 [2, 2, 3, 63853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr63853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7662371 : Nat.Prime 7662371 := 
  lucas 2 [2, 5, 766237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr766237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1275011 : Nat.Prime 1275011 := 
  lucas 6 [2, 5, 11, 67, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr67, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10200089 : Nat.Prime 10200089 := 
  lucas 3 [2, 2, 2, 1275011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1275011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40719727264680907 : PrimeCert.Good 11 40719727264680907 :=
  fun _ => ⟨3, by decide, by decide, success [521, 7662371, 10200089] ⟨pr521, pr7662371, pr10200089, trivial⟩ (by decide +kernel)⟩
theorem item40736815520113231 : PrimeCert.Good 11 40736815520113231 :=
  composite 89 (by decide +kernel)
theorem item40748761280688091 : PrimeCert.Good 11 40748761280688091 :=
  composite 347 (by decide +kernel)
theorem item40783704154343431 : PrimeCert.Good 11 40783704154343431 :=
  composite 263657 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr63241 : Nat.Prime 63241 := 
  lucas 7 [2, 2, 2, 3, 5, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr129008802631 : Nat.Prime 129008802631 := 
  lucas 3 [2, 3, 5, 223, 4241, 4547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr223, pr4241, pr4547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40793228435935483 : PrimeCert.Good 11 40793228435935483 :=
  fun _ => ⟨7, by decide, by decide, success [5, 63241, 129008802631] ⟨pr5, pr63241, pr129008802631, trivial⟩ (by decide +kernel)⟩
theorem item40811791165965439 : PrimeCert.Good 11 40811791165965439 :=
  composite 17 (by decide +kernel)
theorem item40837931619550027 : PrimeCert.Good 11 40837931619550027 :=
  composite 1429 (by decide +kernel)
theorem item40862059391983039 : PrimeCert.Good 11 40862059391983039 :=
  composite 7 (by decide +kernel)
theorem item40876865257471639 : PrimeCert.Good 11 40876865257471639 :=
  composite 11 (by decide +kernel)
theorem item40904252007272539 : PrimeCert.Good 11 40904252007272539 :=
  composite 83 (by decide +kernel)
theorem item40953712960985623 : PrimeCert.Good 11 40953712960985623 :=
  composite 5003 (by decide +kernel)
theorem item40955124385874239 : PrimeCert.Good 11 40955124385874239 :=
  composite 181 (by decide +kernel)
theorem item41004561881105503 : PrimeCert.Good 11 41004561881105503 :=
  composite 1297 (by decide +kernel)
theorem item41013578210412931 : PrimeCert.Good 11 41013578210412931 :=
  composite 109 (by decide +kernel)
theorem item41040709188475651 : PrimeCert.Good 11 41040709188475651 :=
  composite 6577 (by decide +kernel)
theorem item41087098714270039 : PrimeCert.Good 11 41087098714270039 :=
  composite 557 (by decide +kernel)
theorem item41139539586086083 : PrimeCert.Good 11 41139539586086083 :=
  composite 941 (by decide +kernel)
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr27733 : Nat.Prime 27733 := 
  lucas 2 [2, 2, 3, 2311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr166399 : Nat.Prime 166399 := 
  lucas 6 [2, 3, 27733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr27733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr230863 : Nat.Prime 230863 := 
  lucas 3 [2, 3, 109, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr923453 : Nat.Prime 923453 := 
  lucas 2 [2, 2, 230863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr230863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797863393 : Nat.Prime 797863393 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 923453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr923453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7978633931 : Nat.Prime 7978633931 := 
  lucas 2 [2, 5, 797863393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr797863393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41156737932020587 : PrimeCert.Good 11 41156737932020587 :=
  fun _ => ⟨11, by decide, by decide, success [31, 166399, 7978633931] ⟨pr31, pr166399, pr7978633931, trivial⟩ (by decide +kernel)⟩
theorem item41213645454807403 : PrimeCert.Good 11 41213645454807403 :=
  composite 29 (by decide +kernel)
theorem item41240175221246551 : PrimeCert.Good 11 41240175221246551 :=
  composite 11 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr67399 : Nat.Prime 67399 := 
  lucas 3 [2, 3, 47, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2291567 : Nat.Prime 2291567 := 
  lucas 5 [2, 17, 67399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr67399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18332537 : Nat.Prime 18332537 := 
  lucas 3 [2, 2, 2, 2291567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2291567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr347989 : Nat.Prime 347989 := 
  lucas 10 [2, 2, 3, 47, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7655759 : Nat.Prime 7655759 := 
  lucas 11 [2, 11, 347989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr347989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107180627 : Nat.Prime 107180627 := 
  lucas 2 [2, 7, 7655759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7655759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41262749013374683 : PrimeCert.Good 11 41262749013374683 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 18332537, 107180627] ⟨pr3, pr7, pr18332537, pr107180627, trivial⟩ (by decide +kernel)⟩
theorem item41312251589281639 : PrimeCert.Good 11 41312251589281639 :=
  composite 59 (by decide +kernel)
theorem item41326259330203387 : PrimeCert.Good 11 41326259330203387 :=
  composite 41 (by decide +kernel)
theorem item41329020332281651 : PrimeCert.Good 11 41329020332281651 :=
  composite 41 (by decide +kernel)
theorem item41369359408034407 : PrimeCert.Good 11 41369359408034407 :=
  composite 4751 (by decide +kernel)
theorem item41381259128824003 : PrimeCert.Good 11 41381259128824003 :=
  composite 281 (by decide +kernel)
theorem item41397338166208207 : PrimeCert.Good 11 41397338166208207 :=
  composite 23 (by decide +kernel)
theorem item41405701329713779 : PrimeCert.Good 11 41405701329713779 :=
  composite 1151 (by decide +kernel)
theorem item41417207486793079 : PrimeCert.Good 11 41417207486793079 :=
  composite 72019 (by decide +kernel)
theorem item41460083618128639 : PrimeCert.Good 11 41460083618128639 :=
  composite 383081 (by decide +kernel)
theorem item41489631013484851 : PrimeCert.Good 11 41489631013484851 :=
  composite 424697309 (by decide +kernel)
theorem item41537601902839723 : PrimeCert.Good 11 41537601902839723 :=
  composite 1307309 (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr303053 : Nat.Prime 303053 := 
  lucas 2 [2, 2, 239, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr239, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr35154149 : Nat.Prime 35154149 := 
  lucas 2 [2, 2, 29, 303053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr303053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr912269 : Nat.Prime 912269 := 
  lucas 2 [2, 2, 7, 31, 1051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr31, pr1051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13854257432962993 : Nat.Prime 13854257432962993 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 912269, 35154149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr912269, pr35154149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41562772298888983 : PrimeCert.Good 11 41562772298888983 :=
  fun _ => ⟨2, by decide, by decide, success [3, 13854257432962993] ⟨pr3, pr13854257432962993, trivial⟩ (by decide +kernel)⟩
theorem item41585134440403303 : PrimeCert.Good 11 41585134440403303 :=
  composite 43 (by decide +kernel)
theorem item41698958126925823 : PrimeCert.Good 11 41698958126925823 :=
  composite 24139231 (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr12037 : Nat.Prime 12037 := 
  lucas 5 [2, 2, 3, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120371 : Nat.Prime 120371 := 
  lucas 2 [2, 5, 12037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr12037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr281641 : Nat.Prime 281641 := 
  lucas 11 [2, 2, 2, 3, 5, 2347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr17573 : Nat.Prime 17573 := 
  lucas 2 [2, 2, 23, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9898554587 : Nat.Prime 9898554587 := 
  lucas 2 [2, 17573, 281641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17573, pr281641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41702461996712227 : PrimeCert.Good 11 41702461996712227 :=
  fun _ => ⟨5, by decide, by decide, success [5, 7, 120371, 9898554587] ⟨pr5, pr7, pr120371, pr9898554587, trivial⟩ (by decide +kernel)⟩
theorem pr9319 : Nat.Prime 9319 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr538481 : Nat.Prime 538481 := 
  lucas 6 [2, 2, 2, 2, 5, 53, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr53, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4951 : Nat.Prime 4951 := by norm_num
theorem pr13912995643393841 : Nat.Prime 13912995643393841 := 
  lucas 12 [2, 2, 2, 2, 5, 7, 4951, 9319, 538481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr4951, pr9319, pr538481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41738986930181587 : PrimeCert.Good 11 41738986930181587 :=
  fun _ => ⟨6, by decide, by decide, success [3, 13912995643393841] ⟨pr3, pr13912995643393841, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7853 : Nat.Prime 7853 := by norm_num
theorem pr47119 : Nat.Prime 47119 := 
  lucas 3 [2, 3, 7853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr68087 : Nat.Prime 68087 := 
  lucas 5 [2, 59, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr685057 : Nat.Prime 685057 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41758084930530427 : PrimeCert.Good 11 41758084930530427 :=
  fun _ => ⟨7, by decide, by decide, success [19, 47119, 68087, 685057] ⟨pr19, pr47119, pr68087, pr685057, trivial⟩ (by decide +kernel)⟩
theorem item41822732150422423 : PrimeCert.Good 11 41822732150422423 :=
  composite 37 (by decide +kernel)
theorem item41834201242401439 : PrimeCert.Good 11 41834201242401439 :=
  composite 379 (by decide +kernel)
theorem item41845059335813479 : PrimeCert.Good 11 41845059335813479 :=
  composite 53 (by decide +kernel)
theorem item41875997285729923 : PrimeCert.Good 11 41875997285729923 :=
  composite 113 (by decide +kernel)
theorem item41897941458206731 : PrimeCert.Good 11 41897941458206731 :=
  composite 79 (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr7933 : Nat.Prime 7933 := by norm_num
theorem pr1142353 : Nat.Prime 1142353 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 7933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4336371989 : Nat.Prime 4336371989 := 
  lucas 2 [2, 2, 13, 73, 1142353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr73, pr1142353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr7883524276003 : Nat.Prime 7883524276003 := 
  lucas 2 [2, 3, 3, 101, 4336371989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr101, pr4336371989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94602291312037 : Nat.Prime 94602291312037 := 
  lucas 2 [2, 2, 3, 7883524276003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7883524276003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item41908815051232903 : PrimeCert.Good 11 41908815051232903 :=
  fun _ => ⟨9, by decide, by decide, success [443, 94602291312037] ⟨pr443, pr94602291312037, trivial⟩ (by decide +kernel)⟩
theorem item41916577456218427 : PrimeCert.Good 11 41916577456218427 :=
  composite 151 (by decide +kernel)
theorem item42016798721727151 : PrimeCert.Good 11 42016798721727151 :=
  composite 7 (by decide +kernel)
theorem item42027487412202727 : PrimeCert.Good 11 42027487412202727 :=
  composite 4349 (by decide +kernel)
theorem item42030670173190927 : PrimeCert.Good 11 42030670173190927 :=
  composite 23 (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr97771 : Nat.Prime 97771 := 
  lucas 3 [2, 3, 5, 3259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr3259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr15497969 : Nat.Prime 15497969 := 
  lucas 3 [2, 2, 2, 2, 37, 47, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr47, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1673780653 : Nat.Prime 1673780653 := 
  lucas 2 [2, 2, 3, 3, 3, 15497969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr15497969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42057332513689039 : PrimeCert.Good 11 42057332513689039 :=
  fun _ => ⟨11, by decide, by decide, success [257, 97771, 1673780653] ⟨pr257, pr97771, pr1673780653, trivial⟩ (by decide +kernel)⟩
theorem item42073992031555087 : PrimeCert.Good 11 42073992031555087 :=
  composite 47 (by decide +kernel)
theorem item42103241290800439 : PrimeCert.Good 11 42103241290800439 :=
  composite 173 (by decide +kernel)
theorem item42154707570045883 : PrimeCert.Good 11 42154707570045883 :=
  composite 31 (by decide +kernel)
theorem pr56951 : Nat.Prime 56951 := 
  lucas 13 [2, 5, 5, 17, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113903 : Nat.Prime 113903 := 
  lucas 5 [2, 56951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54217829 : Nat.Prime 54217829 := 
  lucas 2 [2, 2, 7, 17, 113903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr113903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr345673 : Nat.Prime 345673 := 
  lucas 7 [2, 2, 2, 3, 3, 4801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr4801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8433737821762651 : Nat.Prime 8433737821762651 := 
  lucas 3 [2, 3, 3, 5, 5, 345673, 54217829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr345673, pr54217829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42168689108813383 : PrimeCert.Good 11 42168689108813383 :=
  fun _ => ⟨7, by decide, by decide, success [5, 8433737821762651] ⟨pr5, pr8433737821762651, trivial⟩ (by decide +kernel)⟩
theorem item42200621470448323 : PrimeCert.Good 11 42200621470448323 :=
  composite 777031 (by decide +kernel)
theorem item42287266259768779 : PrimeCert.Good 11 42287266259768779 :=
  composite 59934473 (by decide +kernel)
theorem pr7951 : Nat.Prime 7951 := by norm_num
theorem pr3167 : Nat.Prime 3167 := by norm_num
theorem pr2039549 : Nat.Prime 2039549 := 
  lucas 2 [2, 2, 7, 23, 3167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr3167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr452779879 : Nat.Prime 452779879 := 
  lucas 3 [2, 3, 37, 2039549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr2039549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50711346449 : Nat.Prime 50711346449 := 
  lucas 3 [2, 2, 2, 2, 7, 452779879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr452779879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42336621139680151 : PrimeCert.Good 11 42336621139680151 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 7, 7951, 50711346449] ⟨pr3, pr5, pr7, pr7951, pr50711346449, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr127486369 : Nat.Prime 127486369 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 599, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr599, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr4464572642381 : Nat.Prime 4464572642381 := 
  lucas 2 [2, 2, 5, 17, 103, 127486369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr103, pr127486369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42337542367699279 : PrimeCert.Good 11 42337542367699279 :=
  fun _ => ⟨8, by decide, by decide, success [3, 29, 109, 4464572642381] ⟨pr3, pr29, pr109, pr4464572642381, trivial⟩ (by decide +kernel)⟩
theorem item42398056335727051 : PrimeCert.Good 11 42398056335727051 :=
  composite 13291 (by decide +kernel)
theorem item42463357018920979 : PrimeCert.Good 11 42463357018920979 :=
  composite 2179 (by decide +kernel)
theorem item42493858489773979 : PrimeCert.Good 11 42493858489773979 :=
  composite 17 (by decide +kernel)
theorem item42526762669250107 : PrimeCert.Good 11 42526762669250107 :=
  composite 17 (by decide +kernel)
theorem item42568970004022939 : PrimeCert.Good 11 42568970004022939 :=
  composite 127 (by decide +kernel)
theorem pr12101 : Nat.Prime 12101 := 
  lucas 3 [2, 2, 5, 5, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr272003 : Nat.Prime 272003 := 
  lucas 2 [2, 307, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr307, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr51419 : Nat.Prime 51419 := 
  lucas 2 [2, 47, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1174834269589 : Nat.Prime 1174834269589 := 
  lucas 2 [2, 2, 3, 7, 51419, 272003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr51419, pr272003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item42650008488889531 : PrimeCert.Good 11 42650008488889531 :=
  fun _ => ⟨6, by decide, by decide, success [3, 12101, 1174834269589] ⟨pr3, pr12101, pr1174834269589, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [40610200175901007, 40646320210024783, 40651695682300483, 40688302960653307, 40708640192427979, 40719727264680907, 40736815520113231, 40748761280688091, 40783704154343431, 40793228435935483, 40811791165965439, 40837931619550027, 40862059391983039, 40876865257471639, 40904252007272539, 40953712960985623, 40955124385874239, 41004561881105503, 41013578210412931, 41040709188475651, 41087098714270039, 41139539586086083, 41156737932020587, 41213645454807403, 41240175221246551, 41262749013374683, 41312251589281639, 41326259330203387, 41329020332281651, 41369359408034407, 41381259128824003, 41397338166208207, 41405701329713779, 41417207486793079, 41460083618128639, 41489631013484851, 41537601902839723, 41562772298888983, 41585134440403303, 41698958126925823, 41702461996712227, 41738986930181587, 41758084930530427, 41822732150422423, 41834201242401439, 41845059335813479, 41875997285729923, 41897941458206731, 41908815051232903, 41916577456218427, 42016798721727151, 42027487412202727, 42030670173190927, 42057332513689039, 42073992031555087, 42103241290800439, 42154707570045883, 42168689108813383, 42200621470448323, 42287266259768779, 42336621139680151, 42337542367699279, 42398056335727051, 42463357018920979, 42493858489773979, 42526762669250107, 42568970004022939, 42650008488889531]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item40610200175901007 (
  cons item40646320210024783 (
  cons item40651695682300483 (
  cons item40688302960653307 (
  cons item40708640192427979 (
  cons item40719727264680907 (
  cons item40736815520113231 (
  cons item40748761280688091 (
  cons item40783704154343431 (
  cons item40793228435935483 (
  cons item40811791165965439 (
  cons item40837931619550027 (
  cons item40862059391983039 (
  cons item40876865257471639 (
  cons item40904252007272539 (
  cons item40953712960985623 (
  cons item40955124385874239 (
  cons item41004561881105503 (
  cons item41013578210412931 (
  cons item41040709188475651 (
  cons item41087098714270039 (
  cons item41139539586086083 (
  cons item41156737932020587 (
  cons item41213645454807403 (
  cons item41240175221246551 (
  cons item41262749013374683 (
  cons item41312251589281639 (
  cons item41326259330203387 (
  cons item41329020332281651 (
  cons item41369359408034407 (
  cons item41381259128824003 (
  cons item41397338166208207 (
  cons item41405701329713779 (
  cons item41417207486793079 (
  cons item41460083618128639 (
  cons item41489631013484851 (
  cons item41537601902839723 (
  cons item41562772298888983 (
  cons item41585134440403303 (
  cons item41698958126925823 (
  cons item41702461996712227 (
  cons item41738986930181587 (
  cons item41758084930530427 (
  cons item41822732150422423 (
  cons item41834201242401439 (
  cons item41845059335813479 (
  cons item41875997285729923 (
  cons item41897941458206731 (
  cons item41908815051232903 (
  cons item41916577456218427 (
  cons item42016798721727151 (
  cons item42027487412202727 (
  cons item42030670173190927 (
  cons item42057332513689039 (
  cons item42073992031555087 (
  cons item42103241290800439 (
  cons item42154707570045883 (
  cons item42168689108813383 (
  cons item42200621470448323 (
  cons item42287266259768779 (
  cons item42336621139680151 (
  cons item42337542367699279 (
  cons item42398056335727051 (
  cons item42463357018920979 (
  cons item42493858489773979 (
  cons item42526762669250107 (
  cons item42568970004022939 (
  cons item42650008488889531 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b13
