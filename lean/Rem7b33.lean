import Basic
namespace Sieve.Rem7b33
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item105133848477368587 : PrimeCert.Good 11 105133848477368587 :=
  composite 283 (by decide +kernel)
theorem item105219599459974927 : PrimeCert.Good 11 105219599459974927 :=
  composite 29 (by decide +kernel)
theorem item105230607218284507 : PrimeCert.Good 11 105230607218284507 :=
  composite 3496349 (by decide +kernel)
theorem item105276827438245087 : PrimeCert.Good 11 105276827438245087 :=
  composite 29 (by decide +kernel)
theorem item105379754212640023 : PrimeCert.Good 11 105379754212640023 :=
  composite 59 (by decide +kernel)
theorem item105381841292766403 : PrimeCert.Good 11 105381841292766403 :=
  composite 733 (by decide +kernel)
theorem item105408826981756783 : PrimeCert.Good 11 105408826981756783 :=
  composite 31 (by decide +kernel)
theorem item105445709484914779 : PrimeCert.Good 11 105445709484914779 :=
  composite 337 (by decide +kernel)
theorem item105454730173896007 : PrimeCert.Good 11 105454730173896007 :=
  composite 4903 (by decide +kernel)
theorem item105472992816152539 : PrimeCert.Good 11 105472992816152539 :=
  composite 4517 (by decide +kernel)
theorem item105517657978266283 : PrimeCert.Good 11 105517657978266283 :=
  composite 23 (by decide +kernel)
theorem item105532869356266003 : PrimeCert.Good 11 105532869356266003 :=
  composite 127 (by decide +kernel)
theorem item105704066247110251 : PrimeCert.Good 11 105704066247110251 :=
  composite 63727 (by decide +kernel)
theorem item105751002933328183 : PrimeCert.Good 11 105751002933328183 :=
  composite 117727 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr20963 : Nat.Prime 20963 := 
  lucas 2 [2, 47, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr195581 : Nat.Prime 195581 := 
  lucas 10 [2, 2, 5, 7, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr391163 : Nat.Prime 391163 := 
  lucas 2 [2, 195581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr195581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9387913 : Nat.Prime 9387913 := 
  lucas 5 [2, 2, 2, 3, 391163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr391163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105758308393949131 : PrimeCert.Good 11 105758308393949131 :=
  fun _ => ⟨6, by decide, by decide, success [3, 271, 661, 20963, 9387913] ⟨pr3, pr271, pr661, pr20963, pr9387913, trivial⟩ (by decide +kernel)⟩
theorem item105772659694081207 : PrimeCert.Good 11 105772659694081207 :=
  composite 23 (by decide +kernel)
theorem item105787645056335131 : PrimeCert.Good 11 105787645056335131 :=
  composite 995989 (by decide +kernel)
theorem item105882231879123631 : PrimeCert.Good 11 105882231879123631 :=
  composite 47 (by decide +kernel)
theorem item106019173802086603 : PrimeCert.Good 11 106019173802086603 :=
  composite 151 (by decide +kernel)
theorem item106056273844791439 : PrimeCert.Good 11 106056273844791439 :=
  composite 13 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr26277331 : Nat.Prime 26277331 := 
  lucas 10 [2, 3, 5, 761, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr761, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2111 : Nat.Prime 2111 := by norm_num
theorem pr42221 : Nat.Prime 42221 := 
  lucas 2 [2, 2, 5, 2111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43403189 : Nat.Prime 43403189 := 
  lucas 2 [2, 2, 257, 42221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr257, pr42221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106068356634196051 : PrimeCert.Good 11 106068356634196051 :=
  fun _ => ⟨6, by decide, by decide, success [3, 31, 26277331, 43403189] ⟨pr3, pr31, pr26277331, pr43403189, trivial⟩ (by decide +kernel)⟩
theorem item106113987709003051 : PrimeCert.Good 11 106113987709003051 :=
  composite 1907 (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr19919 : Nat.Prime 19919 := 
  lucas 7 [2, 23, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39839 : Nat.Prime 39839 := 
  lucas 7 [2, 19919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr642877 : Nat.Prime 642877 := 
  lucas 5 [2, 2, 3, 13, 13, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25373069437 : Nat.Prime 25373069437 := 
  lucas 5 [2, 2, 3, 11, 13, 23, 642877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr23, pr642877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106137959896567771 : PrimeCert.Good 11 106137959896567771 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 7, 39839, 25373069437] ⟨pr3, pr5, pr7, pr39839, pr25373069437, trivial⟩ (by decide +kernel)⟩
theorem item106168279873525531 : PrimeCert.Good 11 106168279873525531 :=
  composite 18629497 (by decide +kernel)
theorem item106314025354428607 : PrimeCert.Good 11 106314025354428607 :=
  composite 71492503 (by decide +kernel)
theorem item106330095886308631 : PrimeCert.Good 11 106330095886308631 :=
  composite 4513 (by decide +kernel)
theorem item106426590312141079 : PrimeCert.Good 11 106426590312141079 :=
  composite 182141329 (by decide +kernel)
theorem pr3319 : Nat.Prime 3319 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr12301 : Nat.Prime 12301 := 
  lucas 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr9311609 : Nat.Prime 9311609 := 
  lucas 3 [2, 2, 2, 199, 5849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr199, pr5849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr186232181 : Nat.Prime 186232181 := 
  lucas 2 [2, 2, 5, 9311609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr9311609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372464363 : Nat.Prime 372464363 := 
  lucas 2 [2, 186232181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr186232181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106446267375169327 : PrimeCert.Good 11 106446267375169327 :=
  fun _ => ⟨11, by decide, by decide, success [7, 3319, 12301, 372464363] ⟨pr7, pr3319, pr12301, pr372464363, trivial⟩ (by decide +kernel)⟩
theorem item106480385649084679 : PrimeCert.Good 11 106480385649084679 :=
  composite 199 (by decide +kernel)
theorem item106501025708461231 : PrimeCert.Good 11 106501025708461231 :=
  composite 8307943051 (by decide +kernel)
theorem item106556171258210479 : PrimeCert.Good 11 106556171258210479 :=
  composite 13 (by decide +kernel)
theorem item106558197506770507 : PrimeCert.Good 11 106558197506770507 :=
  composite 292231 (by decide +kernel)
theorem item106590542620473979 : PrimeCert.Good 11 106590542620473979 :=
  composite 113 (by decide +kernel)
theorem item106633591987559407 : PrimeCert.Good 11 106633591987559407 :=
  composite 239 (by decide +kernel)
theorem item106662215892035707 : PrimeCert.Good 11 106662215892035707 :=
  composite 67 (by decide +kernel)
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr19379 : Nat.Prime 19379 := 
  lucas 2 [2, 9689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3139399 : Nat.Prime 3139399 := 
  lucas 3 [2, 3, 3, 3, 3, 19379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr19379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr10067 : Nat.Prime 10067 := 
  lucas 2 [2, 7, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35174099 : Nat.Prime 35174099 := 
  lucas 2 [2, 1747, 10067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1747, pr10067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70348199 : Nat.Prime 70348199 := 
  lucas 11 [2, 35174099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr35174099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106671064681129687 : PrimeCert.Good 11 106671064681129687 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 23, 3139399, 70348199] ⟨pr3, pr7, pr23, pr3139399, pr70348199, trivial⟩ (by decide +kernel)⟩
theorem item106736832892794427 : PrimeCert.Good 11 106736832892794427 :=
  composite 47 (by decide +kernel)
theorem item106748218323905083 : PrimeCert.Good 11 106748218323905083 :=
  composite 701 (by decide +kernel)
theorem item106780842255881707 : PrimeCert.Good 11 106780842255881707 :=
  composite 211 (by decide +kernel)
theorem item106791391004829451 : PrimeCert.Good 11 106791391004829451 :=
  composite 953 (by decide +kernel)
theorem item106817056815582079 : PrimeCert.Good 11 106817056815582079 :=
  composite 7314511 (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr6427 : Nat.Prime 6427 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr30593 : Nat.Prime 30593 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57820771 : Nat.Prime 57820771 := 
  lucas 2 [2, 3, 3, 3, 5, 7, 30593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr7, pr30593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr578207711 : Nat.Prime 578207711 := 
  lucas 7 [2, 5, 57820771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr57820771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106898510815001303 : Nat.Prime 106898510815001303 := 
  lucas 5 [2, 19, 757, 6427, 578207711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr757, pr6427, pr578207711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106898510815001431 : PrimeCert.Good 11 106898510815001431 :=
  fun _ => ⟨7, by decide, by decide, success [106898510815001303] ⟨pr106898510815001303, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr76511 : Nat.Prime 76511 := 
  lucas 7 [2, 5, 7, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr22067 : Nat.Prime 22067 := 
  lucas 2 [2, 11, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr305054209 : Nat.Prime 305054209 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 22067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr22067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item107013911851303423 : PrimeCert.Good 11 107013911851303423 :=
  fun _ => ⟨3, by decide, by decide, success [5, 7, 131, 76511, 305054209] ⟨pr5, pr7, pr131, pr76511, pr305054209, trivial⟩ (by decide +kernel)⟩
theorem item107045663463747439 : PrimeCert.Good 11 107045663463747439 :=
  composite 389 (by decide +kernel)
theorem item107070519132517579 : PrimeCert.Good 11 107070519132517579 :=
  composite 23 (by decide +kernel)
theorem item107081677849218703 : PrimeCert.Good 11 107081677849218703 :=
  composite 557 (by decide +kernel)
theorem item107128452609387763 : PrimeCert.Good 11 107128452609387763 :=
  composite 102669629 (by decide +kernel)
theorem item107262630278344339 : PrimeCert.Good 11 107262630278344339 :=
  composite 222967 (by decide +kernel)
theorem item107267678637384679 : PrimeCert.Good 11 107267678637384679 :=
  composite 3119 (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr163363 : Nat.Prime 163363 := 
  lucas 2 [2, 3, 19, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr321171659 : Nat.Prime 321171659 := 
  lucas 2 [2, 983, 163363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr983, pr163363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2554413096123781 : Nat.Prime 2554413096123781 := 
  lucas 2 [2, 2, 3, 5, 71, 1867, 321171659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr71, pr1867, pr321171659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item107285350037198803 : PrimeCert.Good 11 107285350037198803 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 2554413096123781] ⟨pr2, pr3, pr7, pr2554413096123781, trivial⟩ (by decide +kernel)⟩
theorem item107304621652083787 : PrimeCert.Good 11 107304621652083787 :=
  composite 3373 (by decide +kernel)
theorem item107403740377407979 : PrimeCert.Good 11 107403740377407979 :=
  composite 41 (by decide +kernel)
theorem item107420997392552383 : PrimeCert.Good 11 107420997392552383 :=
  composite 872323 (by decide +kernel)
theorem item107626903573990651 : PrimeCert.Good 11 107626903573990651 :=
  composite 17 (by decide +kernel)
theorem pr3847 : Nat.Prime 3847 := by norm_num
theorem pr61553 : Nat.Prime 61553 := 
  lucas 3 [2, 2, 2, 2, 3847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr10710223 : Nat.Prime 10710223 := 
  lucas 5 [2, 3, 29, 61553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr61553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr15307 : Nat.Prime 15307 := 
  lucas 3 [2, 3, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153071 : Nat.Prime 153071 := 
  lucas 7 [2, 5, 15307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1836853 : Nat.Prime 1836853 := 
  lucas 5 [2, 2, 3, 153071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr153071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35883743972751457 : Nat.Prime 35883743972751457 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 19, 1836853, 10710223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr1836853, pr10710223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item107651231918254627 : PrimeCert.Good 11 107651231918254627 :=
  fun _ => ⟨8, by decide, by decide, success [3, 35883743972751457] ⟨pr3, pr35883743972751457, trivial⟩ (by decide +kernel)⟩
theorem item107735498239617439 : PrimeCert.Good 11 107735498239617439 :=
  composite 59 (by decide +kernel)
theorem item107831922997385203 : PrimeCert.Good 11 107831922997385203 :=
  composite 11799181 (by decide +kernel)
theorem item107855351973561931 : PrimeCert.Good 11 107855351973561931 :=
  composite 179 (by decide +kernel)
theorem item107862443613636307 : PrimeCert.Good 11 107862443613636307 :=
  composite 1321 (by decide +kernel)
theorem item107879038281612115 : PrimeCert.Good 11 107879038281612115 :=
  composite 5 (by decide +kernel)
theorem item107889202916209807 : PrimeCert.Good 11 107889202916209807 :=
  composite 2711 (by decide +kernel)
theorem item107914457517154423 : PrimeCert.Good 11 107914457517154423 :=
  composite 31 (by decide +kernel)
theorem item107976273277129639 : PrimeCert.Good 11 107976273277129639 :=
  composite 2281 (by decide +kernel)
theorem item108029964032498239 : PrimeCert.Good 11 108029964032498239 :=
  composite 6949 (by decide +kernel)
theorem pr26731 : Nat.Prime 26731 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160387 : Nat.Prime 160387 := 
  lucas 2 [2, 3, 26731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr26731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr81817 : Nat.Prime 81817 := 
  lucas 5 [2, 2, 2, 3, 7, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr818171 : Nat.Prime 818171 := 
  lucas 2 [2, 5, 81817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr81817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16037787943 : Nat.Prime 16037787943 := 
  lucas 3 [2, 3, 3, 3, 3, 11, 11, 818171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr11, pr11, pr818171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108034613182185523 : PrimeCert.Good 11 108034613182185523 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 160387, 16037787943] ⟨pr2, pr3, pr7, pr160387, pr16037787943, trivial⟩ (by decide +kernel)⟩
theorem item108057599626714207 : PrimeCert.Good 11 108057599626714207 :=
  composite 29401 (by decide +kernel)
theorem item108200115463893919 : PrimeCert.Good 11 108200115463893919 :=
  composite 251 (by decide +kernel)
theorem item108334240626395023 : PrimeCert.Good 11 108334240626395023 :=
  composite 19 (by decide +kernel)
theorem item108398727047662531 : PrimeCert.Good 11 108398727047662531 :=
  composite 20611 (by decide +kernel)
theorem item108443469195796687 : PrimeCert.Good 11 108443469195796687 :=
  composite 112559 (by decide +kernel)
theorem item108469563257422231 : PrimeCert.Good 11 108469563257422231 :=
  composite 109 (by decide +kernel)
theorem item108521907847601623 : PrimeCert.Good 11 108521907847601623 :=
  composite 37019 (by decide +kernel)
theorem item108554810369591707 : PrimeCert.Good 11 108554810369591707 :=
  composite 11 (by decide +kernel)
theorem pr4999 : Nat.Prime 4999 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr15147089 : Nat.Prime 15147089 := 
  lucas 3 [2, 2, 2, 2, 11, 89, 967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr89, pr967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2271608937331 : Nat.Prime 2271608937331 := 
  lucas 3 [2, 3, 5, 4999, 15147089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr4999, pr15147089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13629653623987 : Nat.Prime 13629653623987 := 
  lucas 3 [2, 3, 2271608937331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2271608937331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108587450422304431 : PrimeCert.Good 11 108587450422304431 :=
  fun _ => ⟨1, by decide, by decide, success [31, 257, 13629653623987] ⟨pr31, pr257, pr13629653623987, trivial⟩ (by decide +kernel)⟩
theorem item108590451701474779 : PrimeCert.Good 11 108590451701474779 :=
  composite 61 (by decide +kernel)
theorem pr17053 : Nat.Prime 17053 := 
  lucas 2 [2, 2, 3, 7, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7541 : Nat.Prime 7541 := by norm_num
theorem pr15083 : Nat.Prime 15083 := 
  lucas 2 [2, 7541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr935147 : Nat.Prime 935147 := 
  lucas 2 [2, 31, 15083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr15083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr205466758253 : Nat.Prime 205466758253 := 
  lucas 2 [2, 2, 7, 7, 19, 59, 935147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr59, pr935147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108618563483140687 : PrimeCert.Good 11 108618563483140687 :=
  fun _ => ⟨3, by decide, by decide, success [31, 17053, 205466758253] ⟨pr31, pr17053, pr205466758253, trivial⟩ (by decide +kernel)⟩
theorem item108693834354440539 : PrimeCert.Good 11 108693834354440539 :=
  composite 211 (by decide +kernel)
theorem item108770248999435003 : PrimeCert.Good 11 108770248999435003 :=
  composite 79 (by decide +kernel)
def entries : List ℕ := [105133848477368587, 105219599459974927, 105230607218284507, 105276827438245087, 105379754212640023, 105381841292766403, 105408826981756783, 105445709484914779, 105454730173896007, 105472992816152539, 105517657978266283, 105532869356266003, 105704066247110251, 105751002933328183, 105758308393949131, 105772659694081207, 105787645056335131, 105882231879123631, 106019173802086603, 106056273844791439, 106068356634196051, 106113987709003051, 106137959896567771, 106168279873525531, 106314025354428607, 106330095886308631, 106426590312141079, 106446267375169327, 106480385649084679, 106501025708461231, 106556171258210479, 106558197506770507, 106590542620473979, 106633591987559407, 106662215892035707, 106671064681129687, 106736832892794427, 106748218323905083, 106780842255881707, 106791391004829451, 106817056815582079, 106898510815001431, 107013911851303423, 107045663463747439, 107070519132517579, 107081677849218703, 107128452609387763, 107262630278344339, 107267678637384679, 107285350037198803, 107304621652083787, 107403740377407979, 107420997392552383, 107626903573990651, 107651231918254627, 107735498239617439, 107831922997385203, 107855351973561931, 107862443613636307, 107879038281612115, 107889202916209807, 107914457517154423, 107976273277129639, 108029964032498239, 108034613182185523, 108057599626714207, 108200115463893919, 108334240626395023, 108398727047662531, 108443469195796687, 108469563257422231, 108521907847601623, 108554810369591707, 108587450422304431, 108590451701474779, 108618563483140687, 108693834354440539, 108770248999435003]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item105133848477368587 (
  cons item105219599459974927 (
  cons item105230607218284507 (
  cons item105276827438245087 (
  cons item105379754212640023 (
  cons item105381841292766403 (
  cons item105408826981756783 (
  cons item105445709484914779 (
  cons item105454730173896007 (
  cons item105472992816152539 (
  cons item105517657978266283 (
  cons item105532869356266003 (
  cons item105704066247110251 (
  cons item105751002933328183 (
  cons item105758308393949131 (
  cons item105772659694081207 (
  cons item105787645056335131 (
  cons item105882231879123631 (
  cons item106019173802086603 (
  cons item106056273844791439 (
  cons item106068356634196051 (
  cons item106113987709003051 (
  cons item106137959896567771 (
  cons item106168279873525531 (
  cons item106314025354428607 (
  cons item106330095886308631 (
  cons item106426590312141079 (
  cons item106446267375169327 (
  cons item106480385649084679 (
  cons item106501025708461231 (
  cons item106556171258210479 (
  cons item106558197506770507 (
  cons item106590542620473979 (
  cons item106633591987559407 (
  cons item106662215892035707 (
  cons item106671064681129687 (
  cons item106736832892794427 (
  cons item106748218323905083 (
  cons item106780842255881707 (
  cons item106791391004829451 (
  cons item106817056815582079 (
  cons item106898510815001431 (
  cons item107013911851303423 (
  cons item107045663463747439 (
  cons item107070519132517579 (
  cons item107081677849218703 (
  cons item107128452609387763 (
  cons item107262630278344339 (
  cons item107267678637384679 (
  cons item107285350037198803 (
  cons item107304621652083787 (
  cons item107403740377407979 (
  cons item107420997392552383 (
  cons item107626903573990651 (
  cons item107651231918254627 (
  cons item107735498239617439 (
  cons item107831922997385203 (
  cons item107855351973561931 (
  cons item107862443613636307 (
  cons item107879038281612115 (
  cons item107889202916209807 (
  cons item107914457517154423 (
  cons item107976273277129639 (
  cons item108029964032498239 (
  cons item108034613182185523 (
  cons item108057599626714207 (
  cons item108200115463893919 (
  cons item108334240626395023 (
  cons item108398727047662531 (
  cons item108443469195796687 (
  cons item108469563257422231 (
  cons item108521907847601623 (
  cons item108554810369591707 (
  cons item108587450422304431 (
  cons item108590451701474779 (
  cons item108618563483140687 (
  cons item108693834354440539 (
  cons item108770248999435003 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b33
