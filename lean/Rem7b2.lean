import Basic
namespace Sieve.Rem7b2
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item6565371294719959 : PrimeCert.Good 11 6565371294719959 :=
  composite 10069 (by decide +kernel)
theorem item6571284062917939 : PrimeCert.Good 11 6571284062917939 :=
  composite 41 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr99529 : Nat.Prime 99529 := 
  lucas 7 [2, 2, 2, 3, 11, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr4028303304257 : Nat.Prime 4028303304257 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 11, 43, 191, 99529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr11, pr43, pr191, pr99529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6586275902460451 : PrimeCert.Good 11 6586275902460451 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 109, 4028303304257] ⟨pr3, pr5, pr109, pr4028303304257, trivial⟩ (by decide +kernel)⟩
theorem item6623972987301727 : PrimeCert.Good 11 6623972987301727 :=
  composite 61 (by decide +kernel)
theorem item6629459928675487 : PrimeCert.Good 11 6629459928675487 :=
  composite 4049 (by decide +kernel)
theorem item6669002687836939 : PrimeCert.Good 11 6669002687836939 :=
  composite 223 (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr9479 : Nat.Prime 9479 := by norm_num
theorem pr18959 : Nat.Prime 18959 := 
  lucas 13 [2, 9479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr310357 : Nat.Prime 310357 := 
  lucas 5 [2, 2, 3, 3, 37, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21724991 : Nat.Prime 21724991 := 
  lucas 13 [2, 5, 7, 310357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr310357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6691881043683151 : PrimeCert.Good 11 6691881043683151 :=
  fun _ => ⟨3, by decide, by decide, success [7, 11, 211, 18959, 21724991] ⟨pr7, pr11, pr211, pr18959, pr21724991, trivial⟩ (by decide +kernel)⟩
theorem item6716098802133151 : PrimeCert.Good 11 6716098802133151 :=
  composite 53 (by decide +kernel)
theorem item6793942209769051 : PrimeCert.Good 11 6793942209769051 :=
  composite 53 (by decide +kernel)
theorem item6830668905195031 : PrimeCert.Good 11 6830668905195031 :=
  composite 13 (by decide +kernel)
theorem item6921942109640539 : PrimeCert.Good 11 6921942109640539 :=
  composite 199 (by decide +kernel)
theorem item6940138933853539 : PrimeCert.Good 11 6940138933853539 :=
  composite 17 (by decide +kernel)
theorem item6977066468456851 : PrimeCert.Good 11 6977066468456851 :=
  composite 13 (by decide +kernel)
theorem item6987855830055703 : PrimeCert.Good 11 6987855830055703 :=
  composite 2213 (by decide +kernel)
theorem item7001823043761739 : PrimeCert.Good 11 7001823043761739 :=
  composite 1814843 (by decide +kernel)
theorem item7005193029677203 : PrimeCert.Good 11 7005193029677203 :=
  composite 2339 (by decide +kernel)
theorem item7039696022862703 : PrimeCert.Good 11 7039696022862703 :=
  composite 101 (by decide +kernel)
theorem item7090336265661223 : PrimeCert.Good 11 7090336265661223 :=
  composite 69597739 (by decide +kernel)
theorem item7125862089595687 : PrimeCert.Good 11 7125862089595687 :=
  composite 17 (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr247729 : Nat.Prime 247729 := 
  lucas 14 [2, 2, 2, 2, 3, 13, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1137163 : Nat.Prime 1137163 := 
  lucas 2 [2, 3, 13, 61, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr61, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4548653 : Nat.Prime 4548653 := 
  lucas 2 [2, 2, 1137163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1137163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6760999554223 : Nat.Prime 6760999554223 := 
  lucas 3 [2, 3, 247729, 4548653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr247729, pr4548653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7200464525247751 : PrimeCert.Good 11 7200464525247751 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 71, 6760999554223] ⟨pr3, pr5, pr71, pr6760999554223, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr15391 : Nat.Prime 15391 := 
  lucas 12 [2, 3, 3, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153911 : Nat.Prime 153911 := 
  lucas 7 [2, 5, 15391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr17663879 : Nat.Prime 17663879 := 
  lucas 7 [2, 1759, 5021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1759, pr5021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7250680303810927 : PrimeCert.Good 11 7250680303810927 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 127, 153911, 17663879] ⟨pr3, pr7, pr127, pr153911, pr17663879, trivial⟩ (by decide +kernel)⟩
theorem item7370854180273627 : PrimeCert.Good 11 7370854180273627 :=
  composite 1723801 (by decide +kernel)
theorem item7376878382308423 : PrimeCert.Good 11 7376878382308423 :=
  composite 211 (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr97829 : Nat.Prime 97829 := 
  lucas 2 [2, 2, 37, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1683441433 : Nat.Prime 1683441433 := 
  lucas 5 [2, 2, 2, 3, 3, 239, 97829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr239, pr97829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr18804040806611 : Nat.Prime 18804040806611 := 
  lucas 6 [2, 5, 1117, 1683441433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, pr1683441433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7389988036998379 : PrimeCert.Good 11 7389988036998379 :=
  fun _ => ⟨8, by decide, by decide, success [3, 131, 18804040806611] ⟨pr3, pr131, pr18804040806611, trivial⟩ (by decide +kernel)⟩
theorem item7458004598972407 : PrimeCert.Good 11 7458004598972407 :=
  composite 19 (by decide +kernel)
theorem item7509848754081031 : PrimeCert.Good 11 7509848754081031 :=
  composite 1381 (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr27733 : Nat.Prime 27733 := 
  lucas 2 [2, 2, 3, 2311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1810397 : Nat.Prime 1810397 := 
  lucas 2 [2, 2, 7, 19, 41, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr41, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr46693198200931 : Nat.Prime 46693198200931 := 
  lucas 3 [2, 3, 5, 31, 27733, 1810397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr27733, pr1810397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7517604910349923 : PrimeCert.Good 11 7517604910349923 :=
  fun _ => ⟨5, by decide, by decide, success [7, 23, 46693198200931] ⟨pr7, pr23, pr46693198200931, trivial⟩ (by decide +kernel)⟩
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr10457 : Nat.Prime 10457 := 
  lucas 3 [2, 2, 2, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr67289 : Nat.Prime 67289 := 
  lucas 3 [2, 2, 2, 13, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7520833130347987 : PrimeCert.Good 11 7520833130347987 :=
  fun _ => ⟨6, by decide, by decide, success [3, 1033, 3449, 10457, 67289] ⟨pr3, pr1033, pr3449, pr10457, pr67289, trivial⟩ (by decide +kernel)⟩
theorem item7582361156684323 : PrimeCert.Good 11 7582361156684323 :=
  composite 223 (by decide +kernel)
theorem item7592897910205339 : PrimeCert.Good 11 7592897910205339 :=
  composite 19 (by decide +kernel)
theorem item7636638213771379 : PrimeCert.Good 11 7636638213771379 :=
  composite 17 (by decide +kernel)
theorem item7641471744498607 : PrimeCert.Good 11 7641471744498607 :=
  composite 167 (by decide +kernel)
theorem item7656983199892303 : PrimeCert.Good 11 7656983199892303 :=
  composite 103 (by decide +kernel)
theorem pr118801 : Nat.Prime 118801 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 3, 5, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41817953 : Nat.Prime 41817953 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 118801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr118801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95701 : Nat.Prime 95701 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8004039840107 : Nat.Prime 8004039840107 := 
  lucas 2 [2, 95701, 41817953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr95701, pr41817953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48024239040643 : Nat.Prime 48024239040643 := 
  lucas 2 [2, 3, 8004039840107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8004039840107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7731902485543651 : PrimeCert.Good 11 7731902485543651 :=
  fun _ => ⟨7, by decide, by decide, success [7, 23, 48024239040643] ⟨pr7, pr23, pr48024239040643, trivial⟩ (by decide +kernel)⟩
theorem item7754186336313607 : PrimeCert.Good 11 7754186336313607 :=
  composite 89 (by decide +kernel)
theorem item7809084270333403 : PrimeCert.Good 11 7809084270333403 :=
  composite 97 (by decide +kernel)
theorem item7824773575922983 : PrimeCert.Good 11 7824773575922983 :=
  composite 193 (by decide +kernel)
theorem item7837782407517031 : PrimeCert.Good 11 7837782407517031 :=
  composite 2084273 (by decide +kernel)
theorem pr6061441 : Nat.Prime 6061441 := 
  lucas 43 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr71963609670761 : Nat.Prime 71963609670761 := 
  lucas 3 [2, 2, 2, 5, 293, 1013, 6061441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr293, pr1013, pr6061441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7844033454112951 : PrimeCert.Good 11 7844033454112951 :=
  fun _ => ⟨1, by decide, by decide, success [109, 71963609670761] ⟨pr109, pr71963609670761, trivial⟩ (by decide +kernel)⟩
theorem item7851312659605507 : PrimeCert.Good 11 7851312659605507 :=
  composite 24967 (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr174263 : Nat.Prime 174263 := 
  lucas 5 [2, 11, 89, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr89, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35552701951027 : Nat.Prime 35552701951027 := 
  lucas 5 [2, 3, 13, 367, 7127, 174263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr367, pr7127, pr174263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item7857147131177479 : PrimeCert.Good 11 7857147131177479 :=
  fun _ => ⟨9, by decide, by decide, success [13, 17, 35552701951027] ⟨pr13, pr17, pr35552701951027, trivial⟩ (by decide +kernel)⟩
theorem item7890739509716683 : PrimeCert.Good 11 7890739509716683 :=
  composite 233 (by decide +kernel)
theorem item7911063227234707 : PrimeCert.Good 11 7911063227234707 :=
  composite 17 (by decide +kernel)
theorem item7911886040334007 : PrimeCert.Good 11 7911886040334007 :=
  composite 1871 (by decide +kernel)
theorem item7971367914762487 : PrimeCert.Good 11 7971367914762487 :=
  composite 47 (by decide +kernel)
theorem item7976420240361451 : PrimeCert.Good 11 7976420240361451 :=
  composite 52057 (by decide +kernel)
theorem item8059684610802931 : PrimeCert.Good 11 8059684610802931 :=
  composite 4758301 (by decide +kernel)
theorem item8063387143684027 : PrimeCert.Good 11 8063387143684027 :=
  composite 797 (by decide +kernel)
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr47969 : Nat.Prime 47969 := 
  lucas 3 [2, 2, 2, 2, 2, 1499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1822823 : Nat.Prime 1822823 := 
  lucas 5 [2, 19, 47969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr47969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5441 : Nat.Prime 5441 := by norm_num
theorem pr10883 : Nat.Prime 10883 := 
  lucas 2 [2, 5441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217661 : Nat.Prime 217661 := 
  lucas 3 [2, 2, 5, 10883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr10883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4353221 : Nat.Prime 4353221 := 
  lucas 2 [2, 2, 5, 217661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr217661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52238653 : Nat.Prime 52238653 := 
  lucas 2 [2, 2, 3, 4353221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4353221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item8093854545081127 : PrimeCert.Good 11 8093854545081127 :=
  fun _ => ⟨9, by decide, by decide, success [5, 17, 1822823, 52238653] ⟨pr5, pr17, pr1822823, pr52238653, trivial⟩ (by decide +kernel)⟩
theorem item8150334310369231 : PrimeCert.Good 11 8150334310369231 :=
  composite 33679 (by decide +kernel)
theorem item8239868390689279 : PrimeCert.Good 11 8239868390689279 :=
  composite 23 (by decide +kernel)
theorem item8245599628619851 : PrimeCert.Good 11 8245599628619851 :=
  composite 8821 (by decide +kernel)
theorem item8260533529531207 : PrimeCert.Good 11 8260533529531207 :=
  composite 2657 (by decide +kernel)
theorem item8285190289762579 : PrimeCert.Good 11 8285190289762579 :=
  composite 157 (by decide +kernel)
theorem item8289451289649679 : PrimeCert.Good 11 8289451289649679 :=
  composite 83 (by decide +kernel)
theorem item8301507197065279 : PrimeCert.Good 11 8301507197065279 :=
  composite 138821 (by decide +kernel)
theorem item8418624683122123 : PrimeCert.Good 11 8418624683122123 :=
  composite 20297 (by decide +kernel)
theorem item8447053792953679 : PrimeCert.Good 11 8447053792953679 :=
  composite 3089 (by decide +kernel)
theorem item8449362193703407 : PrimeCert.Good 11 8449362193703407 :=
  composite 2353073 (by decide +kernel)
theorem item8517204791915983 : PrimeCert.Good 11 8517204791915983 :=
  composite 89 (by decide +kernel)
theorem item8564635204354303 : PrimeCert.Good 11 8564635204354303 :=
  composite 277 (by decide +kernel)
theorem item8619661114519723 : PrimeCert.Good 11 8619661114519723 :=
  composite 2203 (by decide +kernel)
theorem item8636459280864703 : PrimeCert.Good 11 8636459280864703 :=
  composite 8209 (by decide +kernel)
theorem item8730060059851279 : PrimeCert.Good 11 8730060059851279 :=
  composite 229 (by decide +kernel)
theorem item8775720754111123 : PrimeCert.Good 11 8775720754111123 :=
  composite 23 (by decide +kernel)
theorem item8821924663470307 : PrimeCert.Good 11 8821924663470307 :=
  composite 4657 (by decide +kernel)
theorem item8853796325681287 : PrimeCert.Good 11 8853796325681287 :=
  composite 23 (by decide +kernel)
theorem item8872451334205531 : PrimeCert.Good 11 8872451334205531 :=
  composite 3539 (by decide +kernel)
theorem item8879281444552723 : PrimeCert.Good 11 8879281444552723 :=
  composite 109 (by decide +kernel)
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr297233 : Nat.Prime 297233 := 
  lucas 3 [2, 2, 2, 2, 13, 1429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr1429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5944661 : Nat.Prime 5944661 := 
  lucas 13 [2, 2, 5, 297233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr297233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1017939970997 : Nat.Prime 1017939970997 := 
  lucas 2 [2, 2, 13, 37, 89, 5944661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr89, pr5944661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item8883562126890823 : PrimeCert.Good 11 8883562126890823 :=
  fun _ => ⟨2, by decide, by decide, success [3, 2909, 1017939970997] ⟨pr3, pr2909, pr1017939970997, trivial⟩ (by decide +kernel)⟩
theorem item9042244889427583 : PrimeCert.Good 11 9042244889427583 :=
  composite 31 (by decide +kernel)
theorem item9047726750687983 : PrimeCert.Good 11 9047726750687983 :=
  composite 1789 (by decide +kernel)
theorem item9078834880229479 : PrimeCert.Good 11 9078834880229479 :=
  composite 29 (by decide +kernel)
theorem item9097304777318383 : PrimeCert.Good 11 9097304777318383 :=
  composite 1621 (by decide +kernel)
theorem item9099363464147923 : PrimeCert.Good 11 9099363464147923 :=
  composite 491 (by decide +kernel)
theorem item9166905022707079 : PrimeCert.Good 11 9166905022707079 :=
  composite 41 (by decide +kernel)
theorem item9192223620528307 : PrimeCert.Good 11 9192223620528307 :=
  composite 23 (by decide +kernel)
theorem item9273788421103627 : PrimeCert.Good 11 9273788421103627 :=
  composite 29 (by decide +kernel)
def entries : List ℕ := [6565371294719959, 6571284062917939, 6586275902460451, 6623972987301727, 6629459928675487, 6669002687836939, 6691881043683151, 6716098802133151, 6793942209769051, 6830668905195031, 6921942109640539, 6940138933853539, 6977066468456851, 6987855830055703, 7001823043761739, 7005193029677203, 7039696022862703, 7090336265661223, 7125862089595687, 7200464525247751, 7250680303810927, 7370854180273627, 7376878382308423, 7389988036998379, 7458004598972407, 7509848754081031, 7517604910349923, 7520833130347987, 7582361156684323, 7592897910205339, 7636638213771379, 7641471744498607, 7656983199892303, 7731902485543651, 7754186336313607, 7809084270333403, 7824773575922983, 7837782407517031, 7844033454112951, 7851312659605507, 7857147131177479, 7890739509716683, 7911063227234707, 7911886040334007, 7971367914762487, 7976420240361451, 8059684610802931, 8063387143684027, 8093854545081127, 8150334310369231, 8239868390689279, 8245599628619851, 8260533529531207, 8285190289762579, 8289451289649679, 8301507197065279, 8418624683122123, 8447053792953679, 8449362193703407, 8517204791915983, 8564635204354303, 8619661114519723, 8636459280864703, 8730060059851279, 8775720754111123, 8821924663470307, 8853796325681287, 8872451334205531, 8879281444552723, 8883562126890823, 9042244889427583, 9047726750687983, 9078834880229479, 9097304777318383, 9099363464147923, 9166905022707079, 9192223620528307, 9273788421103627]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item6565371294719959 (
  cons item6571284062917939 (
  cons item6586275902460451 (
  cons item6623972987301727 (
  cons item6629459928675487 (
  cons item6669002687836939 (
  cons item6691881043683151 (
  cons item6716098802133151 (
  cons item6793942209769051 (
  cons item6830668905195031 (
  cons item6921942109640539 (
  cons item6940138933853539 (
  cons item6977066468456851 (
  cons item6987855830055703 (
  cons item7001823043761739 (
  cons item7005193029677203 (
  cons item7039696022862703 (
  cons item7090336265661223 (
  cons item7125862089595687 (
  cons item7200464525247751 (
  cons item7250680303810927 (
  cons item7370854180273627 (
  cons item7376878382308423 (
  cons item7389988036998379 (
  cons item7458004598972407 (
  cons item7509848754081031 (
  cons item7517604910349923 (
  cons item7520833130347987 (
  cons item7582361156684323 (
  cons item7592897910205339 (
  cons item7636638213771379 (
  cons item7641471744498607 (
  cons item7656983199892303 (
  cons item7731902485543651 (
  cons item7754186336313607 (
  cons item7809084270333403 (
  cons item7824773575922983 (
  cons item7837782407517031 (
  cons item7844033454112951 (
  cons item7851312659605507 (
  cons item7857147131177479 (
  cons item7890739509716683 (
  cons item7911063227234707 (
  cons item7911886040334007 (
  cons item7971367914762487 (
  cons item7976420240361451 (
  cons item8059684610802931 (
  cons item8063387143684027 (
  cons item8093854545081127 (
  cons item8150334310369231 (
  cons item8239868390689279 (
  cons item8245599628619851 (
  cons item8260533529531207 (
  cons item8285190289762579 (
  cons item8289451289649679 (
  cons item8301507197065279 (
  cons item8418624683122123 (
  cons item8447053792953679 (
  cons item8449362193703407 (
  cons item8517204791915983 (
  cons item8564635204354303 (
  cons item8619661114519723 (
  cons item8636459280864703 (
  cons item8730060059851279 (
  cons item8775720754111123 (
  cons item8821924663470307 (
  cons item8853796325681287 (
  cons item8872451334205531 (
  cons item8879281444552723 (
  cons item8883562126890823 (
  cons item9042244889427583 (
  cons item9047726750687983 (
  cons item9078834880229479 (
  cons item9097304777318383 (
  cons item9099363464147923 (
  cons item9166905022707079 (
  cons item9192223620528307 (
  cons item9273788421103627 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b2
