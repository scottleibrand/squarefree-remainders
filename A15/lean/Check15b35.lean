import Extra
namespace Sieve.Check15b35
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr93059 : Nat.Prime 93059 := 
  lucas 2 [2, 7, 17, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1302827 : Nat.Prime 1302827 := 
  lucas 2 [2, 7, 93059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr93059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr865829 : Nat.Prime 865829 := 
  lucas 2 [2, 2, 233, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr233, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1731659 : Nat.Prime 1731659 := 
  lucas 2 [2, 865829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr865829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3463319 : Nat.Prime 3463319 := 
  lucas 13 [2, 1731659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1731659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623397421 : Nat.Prime 623397421 := 
  lucas 2 [2, 2, 3, 3, 5, 3463319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr3463319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item730148913636441149 : Extra.Classified 730148913636441149 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [29, 31, 1302827, 623397421] ⟨pr29, pr31, pr1302827, pr623397421, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr28181 : Nat.Prime 28181 := 
  lucas 2 [2, 2, 5, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr9905561 : Nat.Prime 9905561 := 
  lucas 3 [2, 2, 2, 5, 7, 17, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr17, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item730863831956486377 : Extra.Classified 730863831956486377 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 151, 2477, 28181, 9905561] ⟨pr7, pr151, pr2477, pr28181, pr9905561, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr318007 : Nat.Prime 318007 := 
  lucas 3 [2, 3, 3, 3, 3, 13, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr13, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1908043 : Nat.Prime 1908043 := 
  lucas 5 [2, 3, 318007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr318007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1670687 : Nat.Prime 1670687 := 
  lucas 5 [2, 293, 2851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr293, pr2851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr344161523 : Nat.Prime 344161523 := 
  lucas 2 [2, 103, 1670687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr1670687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item730879258115221321 : Extra.Classified 730879258115221321 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 53, 1908043, 344161523] ⟨pr3, pr7, pr53, pr1908043, pr344161523, trivial⟩ (by decide +kernel)⟩
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr4597 : Nat.Prime 4597 := by norm_num
theorem pr27583 : Nat.Prime 27583 := 
  lucas 3 [2, 3, 4597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr12604140953 : Nat.Prime 12604140953 := 
  lucas 3 [2, 2, 2, 13, 17, 31, 41, 71, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr17, pr31, pr41, pr71, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item731129021863578209 : Extra.Classified 731129021863578209 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 701, 27583, 12604140953] ⟨pr3, pr701, pr27583, pr12604140953, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr169343 : Nat.Prime 169343 := 
  lucas 5 [2, 227, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12782009641 : Nat.Prime 12782009641 := 
  lucas 38 [2, 2, 2, 3, 5, 17, 37, 169343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17, pr37, pr169343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item731280948348337391 : Extra.Classified 731280948348337391 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 1021, 1601, 12782009641] ⟨pr5, pr7, pr1021, pr1601, pr12782009641, trivial⟩ (by decide +kernel)⟩
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr573047 : Nat.Prime 573047 := 
  lucas 5 [2, 181, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr181, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr15817 : Nat.Prime 15817 := 
  lucas 5 [2, 2, 2, 3, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr608226919 : Nat.Prime 608226919 := 
  lucas 6 [2, 3, 13, 17, 29, 15817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr17, pr29, pr15817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item731590941018353123 : Extra.Classified 731590941018353123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2099, 573047, 608226919] ⟨pr2099, pr573047, pr608226919, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr32117 : Nat.Prime 32117 := 
  lucas 2 [2, 2, 7, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr993186109 : Nat.Prime 993186109 := 
  lucas 2 [2, 2, 3, 3, 859, 32117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr859, pr32117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item731947855258883873 : Extra.Classified 731947855258883873 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 7, 557, 12601, 993186109] ⟨pr3, pr5, pr7, pr557, pr12601, pr993186109, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr895529 : Nat.Prime 895529 := 
  lucas 3 [2, 2, 2, 23, 31, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr31, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10746349 : Nat.Prime 10746349 := 
  lucas 10 [2, 2, 3, 895529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr895529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr71158993 : Nat.Prime 71158993 := 
  lucas 7 [2, 2, 2, 2, 3, 37, 103, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr37, pr103, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item733346698962628291 : Extra.Classified 733346698962628291 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 137, 10746349, 71158993] ⟨pr7, pr137, pr10746349, pr71158993, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr92317 : Nat.Prime 92317 := 
  lucas 6 [2, 2, 3, 7, 7, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183826001919691 : Nat.Prime 183826001919691 := 
  lucas 2 [2, 3, 3, 3, 5, 13, 13, 17, 17, 151, 92317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr13, pr13, pr17, pr17, pr151, pr92317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34926940364741291 : Nat.Prime 34926940364741291 := 
  lucas 2 [2, 5, 19, 183826001919691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr183826001919691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item733465747659567127 : Extra.Classified 733465747659567127 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 34926940364741291] ⟨pr3, pr7, pr34926940364741291, trivial⟩ (by decide +kernel)⟩
theorem pr7643 : Nat.Prime 7643 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1626487 : Nat.Prime 1626487 := 
  lucas 3 [2, 3, 307, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr307, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr328061 : Nat.Prime 328061 := 
  lucas 2 [2, 2, 5, 47, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr47, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3936733 : Nat.Prime 3936733 := 
  lucas 5 [2, 2, 3, 328061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr328061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item734077099409994391 : Extra.Classified 734077099409994391 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 7643, 1626487, 3936733] ⟨pr3, pr5, pr7643, pr1626487, pr3936733, trivial⟩ (by decide +kernel)⟩
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr104623 : Nat.Prime 104623 := 
  lucas 7 [2, 3, 7, 47, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr47, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37493 : Nat.Prime 37493 := 
  lucas 2 [2, 2, 7, 13, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2774483 : Nat.Prime 2774483 := 
  lucas 2 [2, 37, 37493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr37493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1703532563 : Nat.Prime 1703532563 := 
  lucas 2 [2, 307, 2774483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr307, pr2774483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item734123963148307139 : Extra.Classified 734123963148307139 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 1373, 104623, 1703532563] ⟨pr3, pr1373, pr104623, pr1703532563, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr9173 : Nat.Prime 9173 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr14983 : Nat.Prime 14983 := 
  lucas 3 [2, 3, 11, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6802283 : Nat.Prime 6802283 := 
  lucas 2 [2, 227, 14983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr227, pr14983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18774301081 : Nat.Prime 18774301081 := 
  lucas 11 [2, 2, 2, 3, 5, 23, 6802283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr23, pr6802283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item734504071175299541 : Extra.Classified 734504071175299541 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 853, 9173, 18774301081] ⟨pr5, pr853, pr9173, pr18774301081, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr26879 : Nat.Prime 26879 := 
  lucas 13 [2, 89, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53759 : Nat.Prime 53759 := 
  lucas 17 [2, 26879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr26879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21933673 : Nat.Prime 21933673 := 
  lucas 5 [2, 2, 2, 3, 17, 53759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr53759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40796631781 : Nat.Prime 40796631781 := 
  lucas 2 [2, 2, 3, 5, 31, 21933673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr21933673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr26431 : Nat.Prime 26431 := 
  lucas 3 [2, 3, 5, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23722507041279443 : Nat.Prime 23722507041279443 := 
  lucas 2 [2, 11, 26431, 40796631781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr26431, pr40796631781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item735397718279662741 : Extra.Classified 735397718279662741 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 23722507041279443] ⟨pr31, pr23722507041279443, trivial⟩ (by decide +kernel)⟩
theorem pr50909 : Nat.Prime 50909 := 
  lucas 2 [2, 2, 11, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr2017621 : Nat.Prime 2017621 := 
  lucas 2 [2, 2, 3, 3, 5, 11, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1497074783 : Nat.Prime 1497074783 := 
  lucas 5 [2, 7, 53, 2017621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr53, pr2017621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6402024730730749 : Nat.Prime 6402024730730749 := 
  lucas 2 [2, 2, 3, 7, 50909, 1497074783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr50909, pr1497074783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item736232844034036199 : Extra.Classified 736232844034036199 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 23, 6402024730730749] ⟨pr5, pr23, pr6402024730730749, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr631359331 : Nat.Prime 631359331 := 
  lucas 3 [2, 3, 5, 7, 31, 293, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr31, pr293, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr2233029563440661 : Nat.Prime 2233029563440661 := 
  lucas 2 [2, 2, 5, 89, 1987, 631359331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr89, pr1987, pr631359331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147379951187083627 : Nat.Prime 147379951187083627 := 
  lucas 2 [2, 3, 11, 2233029563440661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr2233029563440661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item736899755935420183 : Extra.Classified 736899755935420183 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 147379951187083627] ⟨pr5, pr147379951187083627, trivial⟩ (by decide +kernel)⟩
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr15259 : Nat.Prime 15259 := 
  lucas 2 [2, 3, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6774997 : Nat.Prime 6774997 := 
  lucas 2 [2, 2, 3, 37, 15259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr15259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr25523 : Nat.Prime 25523 := 
  lucas 2 [2, 7, 1823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51047 : Nat.Prime 51047 := 
  lucas 5 [2, 25523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11740811 : Nat.Prime 11740811 := 
  lucas 6 [2, 5, 23, 51047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr51047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item737292958775509907 : Extra.Classified 737292958775509907 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 23, 31, 6774997, 11740811] ⟨pr13, pr23, pr31, pr6774997, pr11740811, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr11047 : Nat.Prime 11047 := 
  lucas 3 [2, 3, 7, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9929 : Nat.Prime 9929 := by norm_num
theorem pr494901711457 : Nat.Prime 494901711457 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 47, 9929, 11047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr47, pr9929, pr11047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61367812220669 : Nat.Prime 61367812220669 := 
  lucas 2 [2, 2, 31, 494901711457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr494901711457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item737579735080228903 : Extra.Classified 737579735080228903 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 17, 101, 61367812220669] ⟨pr7, pr17, pr101, pr61367812220669, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr27409 : Nat.Prime 27409 := 
  lucas 13 [2, 2, 2, 2, 3, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr64301 : Nat.Prime 64301 := 
  lucas 2 [2, 2, 5, 5, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr128603 : Nat.Prime 128603 := 
  lucas 2 [2, 64301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr64301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4909 : Nat.Prime 4909 := by norm_num
theorem pr343631 : Nat.Prime 343631 := 
  lucas 7 [2, 5, 7, 4909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr4909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item737656067863334981 : Extra.Classified 737656067863334981 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 29, 27409, 128603, 343631] ⟨pr3, pr7, pr29, pr27409, pr128603, pr343631, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr71339 : Nat.Prime 71339 := 
  lucas 2 [2, 53, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr5471 : Nat.Prime 5471 := by norm_num
theorem pr4645765303 : Nat.Prime 4645765303 := 
  lucas 3 [2, 3, 307, 461, 5471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr307, pr461, pr5471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item738081806867246767 : Extra.Classified 738081806867246767 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [17, 131, 71339, 4645765303] ⟨pr17, pr131, pr71339, pr4645765303, trivial⟩ (by decide +kernel)⟩
theorem pr6397 : Nat.Prime 6397 := by norm_num
theorem pr2383 : Nat.Prime 2383 := by norm_num
theorem pr28597 : Nat.Prime 28597 := 
  lucas 2 [2, 2, 3, 2383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr806962421 : Nat.Prime 806962421 := 
  lucas 2 [2, 2, 5, 11, 1439, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr1439, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item738108388741488041 : Extra.Classified 738108388741488041 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 6397, 28597, 806962421] ⟨pr5, pr6397, pr28597, pr806962421, trivial⟩ (by decide +kernel)⟩
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr38923 : Nat.Prime 38923 := 
  lucas 2 [2, 3, 13, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79187 : Nat.Prime 79187 := 
  lucas 5 [2, 17, 17, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr17, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7949 : Nat.Prime 7949 := by norm_num
theorem pr7553489557 : Nat.Prime 7553489557 := 
  lucas 2 [2, 2, 3, 7949, 79187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7949, pr79187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item739421252178184181 : Extra.Classified 739421252178184181 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 503, 38923, 7553489557] ⟨pr5, pr503, pr38923, pr7553489557, trivial⟩ (by decide +kernel)⟩
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr11007001 : Nat.Prime 11007001 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 5, 5, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr5, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr120002563 : Nat.Prime 120002563 := 
  lucas 2 [2, 3, 3, 47, 83, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr83, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1920041009 : Nat.Prime 1920041009 := 
  lucas 3 [2, 2, 2, 2, 120002563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr120002563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item739686265713640379 : Extra.Classified 739686265713640379 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 11007001, 1920041009] ⟨pr5, pr7, pr11007001, pr1920041009, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr814381 : Nat.Prime 814381 := 
  lucas 2 [2, 2, 3, 5, 7, 7, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr6763 : Nat.Prime 6763 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr1730557019 : Nat.Prime 1730557019 := 
  lucas 2 [2, 97, 1319, 6763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr1319, pr6763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item742718362248772337 : Extra.Classified 742718362248772337 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [17, 31, 814381, 1730557019] ⟨pr17, pr31, pr814381, pr1730557019, trivial⟩ (by decide +kernel)⟩
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr25183 : Nat.Prime 25183 := 
  lucas 5 [2, 3, 3, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr101531 : Nat.Prime 101531 := 
  lucas 2 [2, 5, 11, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319699939 : Nat.Prime 1319699939 := 
  lucas 2 [2, 67, 97, 101531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr97, pr101531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item742813213655320789 : Extra.Classified 742813213655320789 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 31, 103, 25183, 1319699939] ⟨pr7, pr31, pr103, pr25183, pr1319699939, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [730148913636441149, 730863831956486377, 730879258115221321, 731129021863578209, 731280948348337391, 731590941018353123, 731947855258883873, 733346698962628291, 733465747659567127, 734077099409994391, 734123963148307139, 734504071175299541, 735397718279662741, 736232844034036199, 736899755935420183, 737292958775509907, 737579735080228903, 737656067863334981, 738081806867246767, 738108388741488041, 739421252178184181, 739686265713640379, 742718362248772337, 742813213655320789]
theorem checked : Safe Extra.Classified entries :=
  cons item730148913636441149 (
  cons item730863831956486377 (
  cons item730879258115221321 (
  cons item731129021863578209 (
  cons item731280948348337391 (
  cons item731590941018353123 (
  cons item731947855258883873 (
  cons item733346698962628291 (
  cons item733465747659567127 (
  cons item734077099409994391 (
  cons item734123963148307139 (
  cons item734504071175299541 (
  cons item735397718279662741 (
  cons item736232844034036199 (
  cons item736899755935420183 (
  cons item737292958775509907 (
  cons item737579735080228903 (
  cons item737656067863334981 (
  cons item738081806867246767 (
  cons item738108388741488041 (
  cons item739421252178184181 (
  cons item739686265713640379 (
  cons item742718362248772337 (
  cons item742813213655320789 (nil))))))))))))))))))))))))
end Sieve.Check15b35
