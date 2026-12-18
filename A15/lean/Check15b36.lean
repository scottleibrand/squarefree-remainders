import Extra
namespace Sieve.Check15b36
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr266663 : Nat.Prime 266663 := 
  lucas 10 [2, 11, 17, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr751147 : Nat.Prime 751147 := 
  lucas 2 [2, 3, 11, 19, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr45744852301 : Nat.Prime 45744852301 := 
  lucas 2 [2, 2, 3, 5, 5, 7, 29, 751147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr7, pr29, pr751147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item744106032497637391 : Extra.Classified 744106032497637391 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [61, 266663, 45744852301] ⟨pr61, pr266663, pr45744852301, trivial⟩ (by decide +kernel)⟩
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr60521 : Nat.Prime 60521 := 
  lucas 3 [2, 2, 2, 5, 17, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr138181 : Nat.Prime 138181 := 
  lucas 2 [2, 2, 3, 5, 7, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr4486184347 : Nat.Prime 4486184347 := 
  lucas 3 [2, 3, 7, 773, 138181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr773, pr138181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item744204422612381231 : Extra.Classified 744204422612381231 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [2741, 60521, 4486184347] ⟨pr2741, pr60521, pr4486184347, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr63419 : Nat.Prime 63419 := 
  lucas 2 [2, 37, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126839 : Nat.Prime 126839 := 
  lucas 11 [2, 63419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr63419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3805171 : Nat.Prime 3805171 := 
  lucas 2 [2, 3, 5, 126839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr126839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2801 : Nat.Prime 2801 := by norm_num
theorem pr3989 : Nat.Prime 3989 := by norm_num
theorem pr111731891 : Nat.Prime 111731891 := 
  lucas 2 [2, 5, 2801, 3989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2801, pr3989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr893855129 : Nat.Prime 893855129 := 
  lucas 3 [2, 2, 2, 111731891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr111731891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item744878483700780937 : Extra.Classified 744878483700780937 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 73, 3805171, 893855129] ⟨pr3, pr73, pr3805171, pr893855129, trivial⟩ (by decide +kernel)⟩
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr375281 : Nat.Prime 375281 := 
  lucas 3 [2, 2, 2, 2, 5, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2251687 : Nat.Prime 2251687 := 
  lucas 3 [2, 3, 375281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr375281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr14624761 : Nat.Prime 14624761 := 
  lucas 33 [2, 2, 2, 3, 5, 17, 67, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17, pr67, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24039180481919111 : Nat.Prime 24039180481919111 := 
  lucas 11 [2, 5, 73, 2251687, 14624761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr2251687, pr14624761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item745214594939492953 : Extra.Classified 745214594939492953 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 24039180481919111] ⟨pr31, pr24039180481919111, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr388693 : Nat.Prime 388693 := 
  lucas 2 [2, 2, 3, 3, 3, 59, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr59, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr208501 : Nat.Prime 208501 := 
  lucas 11 [2, 2, 3, 5, 5, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr623834993 : Nat.Prime 623834993 := 
  lucas 3 [2, 2, 2, 2, 11, 17, 208501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr17, pr208501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274487396921 : Nat.Prime 274487396921 := 
  lucas 6 [2, 2, 2, 5, 11, 623834993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr623834993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item746839308399899899 : Extra.Classified 746839308399899899 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 388693, 274487396921] ⟨pr7, pr388693, pr274487396921, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr46861 : Nat.Prime 46861 := 
  lucas 6 [2, 2, 3, 5, 11, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281167 : Nat.Prime 281167 := 
  lucas 19 [2, 3, 46861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr46861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6748009 : Nat.Prime 6748009 := 
  lucas 17 [2, 2, 2, 3, 281167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr281167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr22691 : Nat.Prime 22691 := 
  lucas 2 [2, 5, 2269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5531 : Nat.Prime 5531 := by norm_num
theorem pr5271164683 : Nat.Prime 5271164683 := 
  lucas 7 [2, 3, 7, 5531, 22691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5531, pr22691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item746967201148693183 : Extra.Classified 746967201148693183 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 6748009, 5271164683] ⟨pr3, pr7, pr6748009, pr5271164683, trivial⟩ (by decide +kernel)⟩
theorem pr8363 : Nat.Prime 8363 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr23934907 : Nat.Prime 23934907 := 
  lucas 2 [2, 3, 3, 3, 53, 8363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr53, pr8363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr18427 : Nat.Prime 18427 := 
  lucas 2 [2, 3, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110563 : Nat.Prime 110563 := 
  lucas 2 [2, 3, 18427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr18427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52185737 : Nat.Prime 52185737 := 
  lucas 3 [2, 2, 2, 59, 110563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr59, pr110563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item748187396331058037 : Extra.Classified 748187396331058037 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [599, 23934907, 52185737] ⟨pr599, pr23934907, pr52185737, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr77543 : Nat.Prime 77543 := 
  lucas 5 [2, 137, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155087 : Nat.Prime 155087 := 
  lucas 5 [2, 77543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr77543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33808967 : Nat.Prime 33808967 := 
  lucas 5 [2, 109, 155087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr155087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr9009210672359 : Nat.Prime 9009210672359 := 
  lucas 7 [2, 13, 37, 277, 33808967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr277, pr33808967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1964007926574263 : Nat.Prime 1964007926574263 := 
  lucas 5 [2, 109, 9009210672359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr9009210672359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item748287020024795227 : Extra.Classified 748287020024795227 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 127, 1964007926574263] ⟨pr3, pr127, pr1964007926574263, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr632843 : Nat.Prime 632843 := 
  lucas 2 [2, 7, 17, 2659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr2659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr138799 : Nat.Prime 138799 := 
  lucas 11 [2, 3, 3, 11, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr527027853343 : Nat.Prime 527027853343 := 
  lucas 3 [2, 3, 138799, 632843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr138799, pr632843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3162167120059 : Nat.Prime 3162167120059 := 
  lucas 2 [2, 3, 527027853343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr527027853343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item749209093588462907 : Extra.Classified 749209093588462907 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 11, 17, 181, 3162167120059] ⟨pr7, pr11, pr17, pr181, pr3162167120059, trivial⟩ (by decide +kernel)⟩
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr19843 : Nat.Prime 19843 := 
  lucas 19 [2, 3, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr714349 : Nat.Prime 714349 := 
  lucas 6 [2, 2, 3, 3, 19843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr430093 : Nat.Prime 430093 := 
  lucas 5 [2, 2, 3, 3, 13, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr209941296091 : Nat.Prime 209941296091 := 
  lucas 2 [2, 3, 5, 53, 307, 430093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr53, pr307, pr430093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item749856774606548827 : Extra.Classified 749856774606548827 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 714349, 209941296091] ⟨pr5, pr714349, pr209941296091, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr15073 : Nat.Prime 15073 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr64769163337 : Nat.Prime 64769163337 := 
  lucas 5 [2, 2, 2, 3, 3, 37, 1613, 15073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr37, pr1613, pr15073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr3663862031647417 : Nat.Prime 3663862031647417 := 
  lucas 7 [2, 2, 2, 3, 2357, 64769163337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2357, pr64769163337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item751091716487724581 : Extra.Classified 751091716487724581 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 41, 3663862031647417] ⟨pr5, pr41, pr3663862031647417, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr13367 : Nat.Prime 13367 := 
  lucas 5 [2, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240607 : Nat.Prime 240607 := 
  lucas 5 [2, 3, 3, 13367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3769 : Nat.Prime 3769 := by norm_num
theorem pr309059 : Nat.Prime 309059 := 
  lucas 2 [2, 41, 3769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr3769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr2021053 : Nat.Prime 2021053 := 
  lucas 2 [2, 2, 3, 11, 61, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr61, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item751445278671450449 : Extra.Classified 751445278671450449 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 240607, 309059, 2021053] ⟨pr5, pr240607, pr309059, pr2021053, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29251 : Nat.Prime 29251 := 
  lucas 2 [2, 3, 3, 5, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr637028279 : Nat.Prime 637028279 := 
  lucas 17 [2, 10889, 29251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10889, pr29251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119761316453 : Nat.Prime 119761316453 := 
  lucas 2 [2, 2, 47, 637028279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr637028279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234971702880787 : Nat.Prime 234971702880787 := 
  lucas 3 [2, 3, 3, 109, 119761316453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr109, pr119761316453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item751674477515638637 : Extra.Classified 751674477515638637 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 457, 234971702880787] ⟨pr7, pr457, pr234971702880787, trivial⟩ (by decide +kernel)⟩
theorem pr7043 : Nat.Prime 7043 := by norm_num
theorem pr23002439 : Nat.Prime 23002439 := 
  lucas 11 [2, 23, 71, 7043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr71, pr7043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35323 : Nat.Prime 35323 := 
  lucas 3 [2, 3, 7, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr1558803991 : Nat.Prime 1558803991 := 
  lucas 6 [2, 3, 5, 1471, 35323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1471, pr35323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item752982168034616053 : Extra.Classified 752982168034616053 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 23002439, 1558803991] ⟨pr3, pr7, pr23002439, pr1558803991, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr1948861 : Nat.Prime 1948861 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 3, 5, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11693167 : Nat.Prime 11693167 := 
  lucas 3 [2, 3, 1948861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1948861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6373 : Nat.Prime 6373 := by norm_num
theorem pr267667 : Nat.Prime 267667 := 
  lucas 3 [2, 3, 7, 6373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr6373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr753323337486155633 : Nat.Prime 753323337486155633 := 
  lucas 5 [2, 2, 2, 2, 7, 7, 307, 267667, 11693167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr7, pr307, pr267667, pr11693167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item753323337486155641 : Extra.Classified 753323337486155641 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [753323337486155633] ⟨pr753323337486155633, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr982745447 : Nat.Prime 982745447 := 
  lucas 5 [2, 29, 31, 619, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr619, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr206376543871 : Nat.Prime 206376543871 := 
  lucas 6 [2, 3, 5, 7, 982745447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr982745447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30543728492909 : Nat.Prime 30543728492909 := 
  lucas 2 [2, 2, 37, 206376543871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr206376543871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10323780230603243 : Nat.Prime 10323780230603243 := 
  lucas 2 [2, 13, 13, 30543728492909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr30543728492909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item753635956834036867 : Extra.Classified 753635956834036867 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [73, 10323780230603243] ⟨pr73, pr10323780230603243, trivial⟩ (by decide +kernel)⟩
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr45337 : Nat.Prime 45337 := 
  lucas 5 [2, 2, 2, 3, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2629547 : Nat.Prime 2629547 := 
  lucas 2 [2, 29, 45337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr45337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3704079826987 : Nat.Prime 3704079826987 := 
  lucas 2 [2, 3, 7, 11, 3049, 2629547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr3049, pr2629547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4867160892660919 : Nat.Prime 4867160892660919 := 
  lucas 13 [2, 3, 3, 73, 3704079826987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr73, pr3704079826987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item754409938362450637 : Extra.Classified 754409938362450637 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 31, 4867160892660919] ⟨pr5, pr31, pr4867160892660919, trivial⟩ (by decide +kernel)⟩
theorem pr7213 : Nat.Prime 7213 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr2963 : Nat.Prime 2963 := by norm_num
theorem pr80362487 : Nat.Prime 80362487 := 
  lucas 5 [2, 71, 191, 2963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr191, pr2963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112828931749 : Nat.Prime 112828931749 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 80362487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr80362487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3384867952471 : Nat.Prime 3384867952471 := 
  lucas 3 [2, 3, 5, 112828931749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr112828931749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item756866628776377109 : Extra.Classified 756866628776377109 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [31, 7213, 3384867952471] ⟨pr31, pr7213, pr3384867952471, trivial⟩ (by decide +kernel)⟩
theorem pr17053 : Nat.Prime 17053 := 
  lucas 2 [2, 2, 3, 7, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68213 : Nat.Prime 68213 := 
  lucas 2 [2, 2, 17053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7776283 : Nat.Prime 7776283 := 
  lucas 3 [2, 3, 19, 68213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr68213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9197341 : Nat.Prime 9197341 := 
  lucas 2 [2, 2, 3, 5, 17, 71, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr71, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item757480250374976657 : Extra.Classified 757480250374976657 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 17, 89, 7776283, 9197341] ⟨pr7, pr17, pr89, pr7776283, pr9197341, trivial⟩ (by decide +kernel)⟩
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr9062957 : Nat.Prime 9062957 := 
  lucas 2 [2, 2, 7, 67, 4831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr67, pr4831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr79601 : Nat.Prime 79601 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr2388189203 : Nat.Prime 2388189203 := 
  lucas 2 [2, 7, 2143, 79601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2143, pr79601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item757541961912872677 : Extra.Classified 757541961912872677 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 9062957, 2388189203] ⟨pr5, pr7, pr9062957, pr2388189203, trivial⟩ (by decide +kernel)⟩
theorem pr21977 : Nat.Prime 21977 := 
  lucas 3 [2, 2, 2, 41, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439541 : Nat.Prime 439541 := 
  lucas 2 [2, 2, 5, 21977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr21977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr562651 : Nat.Prime 562651 := 
  lucas 2 [2, 3, 5, 5, 11, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr11, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr3064493 : Nat.Prime 3064493 := 
  lucas 2 [2, 2, 809, 947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr809, pr947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item757874196231538187 : Extra.Classified 757874196231538187 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [439541, 562651, 3064493] ⟨pr439541, pr562651, pr3064493, trivial⟩ (by decide +kernel)⟩
theorem pr2927 : Nat.Prime 2927 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr29153 : Nat.Prime 29153 := 
  lucas 3 [2, 2, 2, 2, 2, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349837 : Nat.Prime 349837 := 
  lucas 2 [2, 2, 3, 29153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr159525673 : Nat.Prime 159525673 := 
  lucas 7 [2, 2, 2, 3, 19, 349837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr349837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr259802234842417 : Nat.Prime 259802234842417 := 
  lucas 10 [2, 2, 2, 2, 3, 7, 37, 131, 159525673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr37, pr131, pr159525673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item760441141383755071 : Extra.Classified 760441141383755071 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [2927, 259802234842417] ⟨pr2927, pr259802234842417, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr16691 : Nat.Prime 16691 := 
  lucas 6 [2, 5, 1669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr300439 : Nat.Prime 300439 := 
  lucas 3 [2, 3, 3, 16691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr16691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10214927 : Nat.Prime 10214927 := 
  lucas 5 [2, 17, 300439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr300439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2635451167 : Nat.Prime 2635451167 := 
  lucas 3 [2, 3, 43, 10214927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr10214927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112043570913839 : Nat.Prime 112043570913839 := 
  lucas 11 [2, 29, 733, 2635451167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr733, pr2635451167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item760663802934052987 : Extra.Classified 760663802934052987 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 73, 112043570913839] ⟨pr3, pr31, pr73, pr112043570913839, trivial⟩ (by decide +kernel)⟩
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr21341 : Nat.Prime 21341 := 
  lucas 2 [2, 2, 5, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr465529 : Nat.Prime 465529 := 
  lucas 19 [2, 2, 2, 3, 7, 17, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr17, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item760699014408139549 : Extra.Classified 760699014408139549 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 1669, 3529, 21341, 465529] ⟨pr13, pr1669, pr3529, pr21341, pr465529, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [744106032497637391, 744204422612381231, 744878483700780937, 745214594939492953, 746839308399899899, 746967201148693183, 748187396331058037, 748287020024795227, 749209093588462907, 749856774606548827, 751091716487724581, 751445278671450449, 751674477515638637, 752982168034616053, 753323337486155641, 753635956834036867, 754409938362450637, 756866628776377109, 757480250374976657, 757541961912872677, 757874196231538187, 760441141383755071, 760663802934052987, 760699014408139549]
theorem checked : Safe Extra.Classified entries :=
  cons item744106032497637391 (
  cons item744204422612381231 (
  cons item744878483700780937 (
  cons item745214594939492953 (
  cons item746839308399899899 (
  cons item746967201148693183 (
  cons item748187396331058037 (
  cons item748287020024795227 (
  cons item749209093588462907 (
  cons item749856774606548827 (
  cons item751091716487724581 (
  cons item751445278671450449 (
  cons item751674477515638637 (
  cons item752982168034616053 (
  cons item753323337486155641 (
  cons item753635956834036867 (
  cons item754409938362450637 (
  cons item756866628776377109 (
  cons item757480250374976657 (
  cons item757541961912872677 (
  cons item757874196231538187 (
  cons item760441141383755071 (
  cons item760663802934052987 (
  cons item760699014408139549 (nil))))))))))))))))))))))))
end Sieve.Check15b36
