import Basic
namespace Sieve.Rem7b16
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item47973590812073203 : PrimeCert.Good 11 47973590812073203 :=
  composite 283 (by decide +kernel)
theorem item48005963378788003 : PrimeCert.Good 11 48005963378788003 :=
  composite 523 (by decide +kernel)
theorem item48010283759388283 : PrimeCert.Good 11 48010283759388283 :=
  composite 3379879 (by decide +kernel)
theorem item48086140631440507 : PrimeCert.Good 11 48086140631440507 :=
  composite 71 (by decide +kernel)
theorem item48088913712138727 : PrimeCert.Good 11 48088913712138727 :=
  composite 101 (by decide +kernel)
theorem item48212324411931439 : PrimeCert.Good 11 48212324411931439 :=
  composite 1429 (by decide +kernel)
theorem item48252251813728939 : PrimeCert.Good 11 48252251813728939 :=
  composite 443 (by decide +kernel)
theorem item48270661094200183 : PrimeCert.Good 11 48270661094200183 :=
  composite 5451349 (by decide +kernel)
theorem item48382639422655903 : PrimeCert.Good 11 48382639422655903 :=
  composite 29 (by decide +kernel)
theorem item48418007027350003 : PrimeCert.Good 11 48418007027350003 :=
  composite 132523 (by decide +kernel)
theorem item48453887559966127 : PrimeCert.Good 11 48453887559966127 :=
  composite 173 (by decide +kernel)
theorem item48590815291087903 : PrimeCert.Good 11 48590815291087903 :=
  composite 199 (by decide +kernel)
theorem item48670118569240387 : PrimeCert.Good 11 48670118569240387 :=
  composite 101 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr49874801 : Nat.Prime 49874801 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 67, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr67, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr12568449853 : Nat.Prime 12568449853 := 
  lucas 2 [2, 2, 3, 3, 7, 49874801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr49874801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr148991 : Nat.Prime 148991 := 
  lucas 13 [2, 5, 47, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48687233713256399 : Nat.Prime 48687233713256399 := 
  lucas 14 [2, 13, 148991, 12568449853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr148991, pr12568449853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item48687233713256527 : PrimeCert.Good 11 48687233713256527 :=
  fun _ => ⟨7, by decide, by decide, success [48687233713256399] ⟨pr48687233713256399, trivial⟩ (by decide +kernel)⟩
theorem item48765046939898587 : PrimeCert.Good 11 48765046939898587 :=
  composite 17 (by decide +kernel)
theorem item48862981882549879 : PrimeCert.Good 11 48862981882549879 :=
  composite 11 (by decide +kernel)
theorem item48875007423205807 : PrimeCert.Good 11 48875007423205807 :=
  composite 607 (by decide +kernel)
theorem item48886737293071483 : PrimeCert.Good 11 48886737293071483 :=
  composite 13 (by decide +kernel)
theorem item48887950521945607 : PrimeCert.Good 11 48887950521945607 :=
  composite 67 (by decide +kernel)
theorem item48947973555774679 : PrimeCert.Good 11 48947973555774679 :=
  composite 139 (by decide +kernel)
theorem item49003823410681003 : PrimeCert.Good 11 49003823410681003 :=
  composite 4931 (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr2785961 : Nat.Prime 2785961 := 
  lucas 3 [2, 2, 2, 5, 17, 17, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr17, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7793 : Nat.Prime 7793 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr3518461571 : Nat.Prime 3518461571 := 
  lucas 2 [2, 5, 13, 23, 151, 7793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr23, pr151, pr7793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49011483584023783 : PrimeCert.Good 11 49011483584023783 :=
  fun _ => ⟨7, by decide, by decide, success [5, 2785961, 3518461571] ⟨pr5, pr2785961, pr3518461571, trivial⟩ (by decide +kernel)⟩
theorem item49021178276282227 : PrimeCert.Good 11 49021178276282227 :=
  composite 991 (by decide +kernel)
theorem item49027267361107879 : PrimeCert.Good 11 49027267361107879 :=
  composite 69160961 (by decide +kernel)
theorem item49061235272006707 : PrimeCert.Good 11 49061235272006707 :=
  composite 911 (by decide +kernel)
theorem item49171430720958739 : PrimeCert.Good 11 49171430720958739 :=
  composite 17 (by decide +kernel)
theorem item49174539474221323 : PrimeCert.Good 11 49174539474221323 :=
  composite 43 (by decide +kernel)
theorem item49178163452171839 : PrimeCert.Good 11 49178163452171839 :=
  composite 71 (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr10091 : Nat.Prime 10091 := 
  lucas 2 [2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20183 : Nat.Prime 20183 := 
  lucas 5 [2, 10091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr282563 : Nat.Prime 282563 := 
  lucas 2 [2, 7, 20183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr20183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr11299 : Nat.Prime 11299 := 
  lucas 3 [2, 3, 7, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr68923901 : Nat.Prime 68923901 := 
  lucas 2 [2, 2, 5, 5, 61, 11299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr61, pr11299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49194719545852339 : PrimeCert.Good 11 49194719545852339 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 421, 282563, 68923901] ⟨pr2, pr3, pr421, pr282563, pr68923901, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr14879 : Nat.Prime 14879 := 
  lucas 7 [2, 43, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29759 : Nat.Prime 29759 := 
  lucas 7 [2, 14879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3035419 : Nat.Prime 3035419 := 
  lucas 2 [2, 3, 17, 29759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr29759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr37337 : Nat.Prime 37337 := 
  lucas 3 [2, 2, 2, 13, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr5415283807 : Nat.Prime 5415283807 := 
  lucas 3 [2, 3, 23, 1051, 37337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr1051, pr37337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49312966074480403 : PrimeCert.Good 11 49312966074480403 :=
  fun _ => ⟨2, by decide, by decide, success [3, 3035419, 5415283807] ⟨pr3, pr3035419, pr5415283807, trivial⟩ (by decide +kernel)⟩
theorem item49329058371083395 : PrimeCert.Good 11 49329058371083395 :=
  composite 5 (by decide +kernel)
theorem item49401032382209239 : PrimeCert.Good 11 49401032382209239 :=
  composite 59295611 (by decide +kernel)
theorem item49405676034775831 : PrimeCert.Good 11 49405676034775831 :=
  composite 199 (by decide +kernel)
theorem item49422424304169331 : PrimeCert.Good 11 49422424304169331 :=
  composite 7001 (by decide +kernel)
theorem item49456527878602987 : PrimeCert.Good 11 49456527878602987 :=
  composite 303590977 (by decide +kernel)
theorem item49481095584790087 : PrimeCert.Good 11 49481095584790087 :=
  composite 1069 (by decide +kernel)
theorem pr9749 : Nat.Prime 9749 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr52081 : Nat.Prime 52081 := 
  lucas 17 [2, 2, 2, 2, 3, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr30097 : Nat.Prime 30097 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr32625149 : Nat.Prime 32625149 := 
  lucas 2 [2, 2, 271, 30097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr271, pr30097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49695051312113299 : PrimeCert.Good 11 49695051312113299 :=
  fun _ => ⟨8, by decide, by decide, success [3, 9749, 52081, 32625149] ⟨pr3, pr9749, pr52081, pr32625149, trivial⟩ (by decide +kernel)⟩
theorem item49736286741471451 : PrimeCert.Good 11 49736286741471451 :=
  composite 11 (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr7722931 : Nat.Prime 7722931 := 
  lucas 2 [2, 3, 5, 17, 19, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr19, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2149754419 : Nat.Prime 2149754419 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 7, 149, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr149, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item49807215134646523 : PrimeCert.Good 11 49807215134646523 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7722931, 2149754419] ⟨pr3, pr7722931, pr2149754419, trivial⟩ (by decide +kernel)⟩
theorem item49816074874927327 : PrimeCert.Good 11 49816074874927327 :=
  composite 1109 (by decide +kernel)
theorem item49905656607176323 : PrimeCert.Good 11 49905656607176323 :=
  composite 29 (by decide +kernel)
theorem item49969867725185839 : PrimeCert.Good 11 49969867725185839 :=
  composite 357437 (by decide +kernel)
theorem item50051880127900879 : PrimeCert.Good 11 50051880127900879 :=
  composite 71 (by decide +kernel)
theorem item50054920288371979 : PrimeCert.Good 11 50054920288371979 :=
  composite 17 (by decide +kernel)
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr52916267 : Nat.Prime 52916267 := 
  lucas 2 [2, 13, 13, 47, 3331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr47, pr3331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item50105095078089031 : PrimeCert.Good 11 50105095078089031 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 5, 7, 1697, 2657, 52916267] ⟨pr2, pr3, pr5, pr7, pr1697, pr2657, pr52916267, trivial⟩ (by decide +kernel)⟩
theorem item50153844003912079 : PrimeCert.Good 11 50153844003912079 :=
  composite 683 (by decide +kernel)
theorem item50192360828442907 : PrimeCert.Good 11 50192360828442907 :=
  composite 353 (by decide +kernel)
theorem item50202821170950883 : PrimeCert.Good 11 50202821170950883 :=
  composite 43 (by decide +kernel)
theorem item50240431697157727 : PrimeCert.Good 11 50240431697157727 :=
  composite 773 (by decide +kernel)
theorem item50326952926953823 : PrimeCert.Good 11 50326952926953823 :=
  composite 349 (by decide +kernel)
theorem item50464555769826223 : PrimeCert.Good 11 50464555769826223 :=
  composite 71 (by decide +kernel)
theorem item50464577101417423 : PrimeCert.Good 11 50464577101417423 :=
  composite 7 (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr123091 : Nat.Prime 123091 := 
  lucas 2 [2, 3, 5, 11, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7729823074331 : Nat.Prime 7729823074331 := 
  lucas 6 [2, 5, 7, 31, 43, 673, 123091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr31, pr43, pr673, pr123091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15459646148663 : Nat.Prime 15459646148663 := 
  lucas 5 [2, 7729823074331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7729823074331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item50475744675385207 : PrimeCert.Good 11 50475744675385207 :=
  fun _ => ⟨9, by decide, by decide, success [5, 653, 15459646148663] ⟨pr5, pr653, pr15459646148663, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr2128669 : Nat.Prime 2128669 := 
  lucas 6 [2, 2, 3, 179, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr179, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21286691 : Nat.Prime 21286691 := 
  lucas 2 [2, 5, 2128669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2128669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr22129 : Nat.Prime 22129 := 
  lucas 19 [2, 2, 2, 2, 3, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr7210882158107813 : Nat.Prime 7210882158107813 := 
  lucas 2 [2, 2, 43, 89, 22129, 21286691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr89, pr22129, pr21286691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item50476175106756739 : PrimeCert.Good 11 50476175106756739 :=
  fun _ => ⟨11, by decide, by decide, success [7, 7210882158107813] ⟨pr7, pr7210882158107813, trivial⟩ (by decide +kernel)⟩
theorem item50555211802398727 : PrimeCert.Good 11 50555211802398727 :=
  composite 19092727 (by decide +kernel)
theorem item50565212382294331 : PrimeCert.Good 11 50565212382294331 :=
  composite 2083 (by decide +kernel)
theorem item50575690001728627 : PrimeCert.Good 11 50575690001728627 :=
  composite 9767 (by decide +kernel)
theorem item50705697607155403 : PrimeCert.Good 11 50705697607155403 :=
  composite 106661 (by decide +kernel)
theorem item50781690532661803 : PrimeCert.Good 11 50781690532661803 :=
  composite 11 (by decide +kernel)
theorem item50901236887471027 : PrimeCert.Good 11 50901236887471027 :=
  composite 19 (by decide +kernel)
theorem item51032455831455487 : PrimeCert.Good 11 51032455831455487 :=
  composite 2778547 (by decide +kernel)
theorem item51056389006614583 : PrimeCert.Good 11 51056389006614583 :=
  composite 3163 (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr18233 : Nat.Prime 18233 := 
  lucas 3 [2, 2, 2, 43, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr43, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr12550357 : Nat.Prime 12550357 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 13, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr13, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51094911396548203 : PrimeCert.Good 11 51094911396548203 :=
  fun _ => ⟨8, by decide, by decide, success [3, 263, 283, 18233, 12550357] ⟨pr3, pr263, pr283, pr18233, pr12550357, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr2927 : Nat.Prime 2927 := by norm_num
theorem pr23417 : Nat.Prime 23417 := 
  lucas 3 [2, 2, 2, 2927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr11801 : Nat.Prime 11801 := 
  lucas 3 [2, 2, 2, 5, 5, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23603 : Nat.Prime 23603 := 
  lucas 2 [2, 11801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47207 : Nat.Prime 47207 := 
  lucas 5 [2, 23603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51124169539466431 : PrimeCert.Good 11 51124169539466431 :=
  fun _ => ⟨7, by decide, by decide, success [7, 1453, 4547, 23417, 47207] ⟨pr7, pr1453, pr4547, pr23417, pr47207, trivial⟩ (by decide +kernel)⟩
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr121349 : Nat.Prime 121349 := 
  lucas 2 [2, 2, 23, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3221 : Nat.Prime 3221 := by norm_num
theorem pr193261 : Nat.Prime 193261 := 
  lucas 2 [2, 2, 3, 5, 3221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr3221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr311653 : Nat.Prime 311653 := 
  lucas 5 [2, 2, 3, 3, 11, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51162266551718851 : PrimeCert.Good 11 51162266551718851 :=
  fun _ => ⟨5, by decide, by decide, success [7, 121349, 193261, 311653] ⟨pr7, pr121349, pr193261, pr311653, trivial⟩ (by decide +kernel)⟩
theorem item51184038047621551 : PrimeCert.Good 11 51184038047621551 :=
  composite 43 (by decide +kernel)
theorem item51281443901649931 : PrimeCert.Good 11 51281443901649931 :=
  composite 37 (by decide +kernel)
theorem item51333443006093539 : PrimeCert.Good 11 51333443006093539 :=
  composite 23 (by decide +kernel)
theorem item51494366800952287 : PrimeCert.Good 11 51494366800952287 :=
  composite 2843 (by decide +kernel)
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr5303707 : Nat.Prime 5303707 := 
  lucas 2 [2, 3, 43, 61, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr61, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1400178649 : Nat.Prime 1400178649 := 
  lucas 19 [2, 2, 2, 3, 11, 5303707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr5303707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item51564124274208883 : PrimeCert.Good 11 51564124274208883 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 23, 67, 569, 1400178649] ⟨pr2, pr3, pr7, pr23, pr67, pr569, pr1400178649, trivial⟩ (by decide +kernel)⟩
theorem item51629184048699583 : PrimeCert.Good 11 51629184048699583 :=
  composite 16673 (by decide +kernel)
theorem item51633418974345223 : PrimeCert.Good 11 51633418974345223 :=
  composite 41 (by decide +kernel)
def entries : List ℕ := [47973590812073203, 48005963378788003, 48010283759388283, 48086140631440507, 48088913712138727, 48212324411931439, 48252251813728939, 48270661094200183, 48382639422655903, 48418007027350003, 48453887559966127, 48590815291087903, 48670118569240387, 48687233713256527, 48765046939898587, 48862981882549879, 48875007423205807, 48886737293071483, 48887950521945607, 48947973555774679, 49003823410681003, 49011483584023783, 49021178276282227, 49027267361107879, 49061235272006707, 49171430720958739, 49174539474221323, 49178163452171839, 49194719545852339, 49312966074480403, 49329058371083395, 49401032382209239, 49405676034775831, 49422424304169331, 49456527878602987, 49481095584790087, 49695051312113299, 49736286741471451, 49807215134646523, 49816074874927327, 49905656607176323, 49969867725185839, 50051880127900879, 50054920288371979, 50105095078089031, 50153844003912079, 50192360828442907, 50202821170950883, 50240431697157727, 50326952926953823, 50464555769826223, 50464577101417423, 50475744675385207, 50476175106756739, 50555211802398727, 50565212382294331, 50575690001728627, 50705697607155403, 50781690532661803, 50901236887471027, 51032455831455487, 51056389006614583, 51094911396548203, 51124169539466431, 51162266551718851, 51184038047621551, 51281443901649931, 51333443006093539, 51494366800952287, 51564124274208883, 51629184048699583, 51633418974345223]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item47973590812073203 (
  cons item48005963378788003 (
  cons item48010283759388283 (
  cons item48086140631440507 (
  cons item48088913712138727 (
  cons item48212324411931439 (
  cons item48252251813728939 (
  cons item48270661094200183 (
  cons item48382639422655903 (
  cons item48418007027350003 (
  cons item48453887559966127 (
  cons item48590815291087903 (
  cons item48670118569240387 (
  cons item48687233713256527 (
  cons item48765046939898587 (
  cons item48862981882549879 (
  cons item48875007423205807 (
  cons item48886737293071483 (
  cons item48887950521945607 (
  cons item48947973555774679 (
  cons item49003823410681003 (
  cons item49011483584023783 (
  cons item49021178276282227 (
  cons item49027267361107879 (
  cons item49061235272006707 (
  cons item49171430720958739 (
  cons item49174539474221323 (
  cons item49178163452171839 (
  cons item49194719545852339 (
  cons item49312966074480403 (
  cons item49329058371083395 (
  cons item49401032382209239 (
  cons item49405676034775831 (
  cons item49422424304169331 (
  cons item49456527878602987 (
  cons item49481095584790087 (
  cons item49695051312113299 (
  cons item49736286741471451 (
  cons item49807215134646523 (
  cons item49816074874927327 (
  cons item49905656607176323 (
  cons item49969867725185839 (
  cons item50051880127900879 (
  cons item50054920288371979 (
  cons item50105095078089031 (
  cons item50153844003912079 (
  cons item50192360828442907 (
  cons item50202821170950883 (
  cons item50240431697157727 (
  cons item50326952926953823 (
  cons item50464555769826223 (
  cons item50464577101417423 (
  cons item50475744675385207 (
  cons item50476175106756739 (
  cons item50555211802398727 (
  cons item50565212382294331 (
  cons item50575690001728627 (
  cons item50705697607155403 (
  cons item50781690532661803 (
  cons item50901236887471027 (
  cons item51032455831455487 (
  cons item51056389006614583 (
  cons item51094911396548203 (
  cons item51124169539466431 (
  cons item51162266551718851 (
  cons item51184038047621551 (
  cons item51281443901649931 (
  cons item51333443006093539 (
  cons item51494366800952287 (
  cons item51564124274208883 (
  cons item51629184048699583 (
  cons item51633418974345223 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b16
