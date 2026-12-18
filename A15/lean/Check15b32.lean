import Extra
namespace Sieve.Check15b32
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr2903 : Nat.Prime 2903 := by norm_num
theorem pr888319 : Nat.Prime 888319 := 
  lucas 11 [2, 3, 3, 17, 2903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr2903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3217491419 : Nat.Prime 3217491419 := 
  lucas 2 [2, 1811, 888319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1811, pr888319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3571415475091 : Nat.Prime 3571415475091 := 
  lucas 2 [2, 3, 5, 37, 3217491419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr37, pr3217491419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr364284378459283 : Nat.Prime 364284378459283 := 
  lucas 2 [2, 3, 17, 3571415475091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr3571415475091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item686676053395748459 : Extra.Classified 686676053395748459 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 13, 29, 364284378459283] ⟨pr5, pr13, pr29, pr364284378459283, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr3919 : Nat.Prime 3919 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr12653 : Nat.Prime 12653 := 
  lucas 2 [2, 2, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr132856501 : Nat.Prime 132856501 := 
  lucas 11 [2, 2, 3, 5, 5, 5, 7, 12653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr7, pr12653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68727730819309 : Nat.Prime 68727730819309 := 
  lucas 10 [2, 2, 3, 11, 3919, 132856501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr3919, pr132856501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item687483491385547991 : Extra.Classified 687483491385547991 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 1429, 68727730819309] ⟨pr7, pr1429, pr68727730819309, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1866113 : Nat.Prime 1866113 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 61, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr61, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr793901 : Nat.Prime 793901 := 
  lucas 2 [2, 2, 5, 5, 17, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr38723 : Nat.Prime 38723 := 
  lucas 2 [2, 19, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77447 : Nat.Prime 77447 := 
  lucas 5 [2, 38723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr38723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr368911504483 : Nat.Prime 368911504483 := 
  lucas 2 [2, 3, 77447, 793901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr77447, pr793901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item688430554365284707 : Extra.Classified 688430554365284707 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1866113, 368911504483] ⟨pr1866113, pr368911504483, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr4794343 : Nat.Prime 4794343 := 
  lucas 3 [2, 3, 7, 211, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr211, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr3001 : Nat.Prime 3001 := by norm_num
theorem pr113404823589527 : Nat.Prime 113404823589527 := 
  lucas 5 [2, 7, 563, 3001, 4794343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr563, pr3001, pr4794343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item688480684012019441 : Extra.Classified 688480684012019441 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [13, 467, 113404823589527] ⟨pr13, pr467, pr113404823589527, trivial⟩ (by decide +kernel)⟩
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr77513 : Nat.Prime 77513 := 
  lucas 3 [2, 2, 2, 9689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr922069 : Nat.Prime 922069 := 
  lucas 6 [2, 2, 3, 3, 7, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98412258456592417 : Nat.Prime 98412258456592417 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 7, 683, 77513, 922069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr683, pr77513, pr922069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item688885809196146923 : Extra.Classified 688885809196146923 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 98412258456592417] ⟨pr7, pr98412258456592417, trivial⟩ (by decide +kernel)⟩
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr5351 : Nat.Prime 5351 := by norm_num
theorem pr203241683 : Nat.Prime 203241683 := 
  lucas 2 [2, 7, 2713, 5351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2713, pr5351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406483367 : Nat.Prime 406483367 := 
  lucas 5 [2, 203241683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr203241683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr261721 : Nat.Prime 261721 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229792103916351121 : Nat.Prime 229792103916351121 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 5, 261721, 406483367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr261721, pr406483367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item689376311749053427 : Extra.Classified 689376311749053427 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 229792103916351121] ⟨pr3, pr229792103916351121, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr42447901 : Nat.Prime 42447901 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 19, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr19, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr2581531 : Nat.Prime 2581531 := 
  lucas 10 [2, 3, 5, 7, 19, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr19, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3252729061 : Nat.Prime 3252729061 := 
  lucas 14 [2, 2, 3, 3, 5, 7, 2581531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr2581531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item690357605805754807 : Extra.Classified 690357605805754807 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 42447901, 3252729061] ⟨pr5, pr42447901, pr3252729061, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr16195019 : Nat.Prime 16195019 := 
  lucas 6 [2, 7, 199, 5813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr199, pr5813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1300283 : Nat.Prime 1300283 := 
  lucas 2 [2, 23, 23, 1229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr23, pr1229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8970753961300603 : Nat.Prime 8970753961300603 := 
  lucas 2 [2, 3, 71, 1300283, 16195019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr1300283, pr16195019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item690748055020154623 : Extra.Classified 690748055020154623 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11, 8970753961300603] ⟨pr7, pr11, pr8970753961300603, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr5107 : Nat.Prime 5107 := by norm_num
theorem pr30643 : Nat.Prime 30643 := 
  lucas 2 [2, 3, 5107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1287007 : Nat.Prime 1287007 := 
  lucas 6 [2, 3, 7, 30643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr30643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11941 : Nat.Prime 11941 := 
  lucas 10 [2, 2, 3, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71647 : Nat.Prime 71647 := 
  lucas 3 [2, 3, 11941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr286589 : Nat.Prime 286589 := 
  lucas 2 [2, 2, 71647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2292713 : Nat.Prime 2292713 := 
  lucas 3 [2, 2, 2, 286589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr286589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27512557 : Nat.Prime 27512557 := 
  lucas 2 [2, 2, 3, 2292713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2292713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item690791321895552607 : Extra.Classified 690791321895552607 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 929, 1287007, 27512557] ⟨pr3, pr7, pr929, pr1287007, pr27512557, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr40373497 : Nat.Prime 40373497 := 
  lucas 5 [2, 2, 2, 3, 3, 683, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr683, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr44976075659 : Nat.Prime 44976075659 := 
  lucas 2 [2, 557, 40373497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr557, pr40373497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3777990355357 : Nat.Prime 3777990355357 := 
  lucas 2 [2, 2, 3, 7, 44976075659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr44976075659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr690941544129820303 : Nat.Prime 690941544129820303 := 
  lucas 11 [2, 3, 11, 17, 163, 3777990355357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr163, pr3777990355357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item690941544129820307 : Extra.Classified 690941544129820307 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [690941544129820303] ⟨pr690941544129820303, trivial⟩ (by decide +kernel)⟩
theorem pr5897 : Nat.Prime 5897 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr5441 : Nat.Prime 5441 := by norm_num
theorem pr10883 : Nat.Prime 10883 := 
  lucas 2 [2, 5441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21767 : Nat.Prime 21767 := 
  lucas 5 [2, 10883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr1323197 : Nat.Prime 1323197 := 
  lucas 2 [2, 2, 7, 7, 43, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr43, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16762780935619 : Nat.Prime 16762780935619 := 
  lucas 2 [2, 3, 97, 21767, 1323197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr21767, pr1323197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item691950834241416733 : Extra.Classified 691950834241416733 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 5897, 16762780935619] ⟨pr7, pr5897, pr16762780935619, trivial⟩ (by decide +kernel)⟩
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr285937 : Nat.Prime 285937 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 23, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr23, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr10709 : Nat.Prime 10709 := 
  lucas 2 [2, 2, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21419 : Nat.Prime 21419 := 
  lucas 2 [2, 10709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1159838851 : Nat.Prime 1159838851 := 
  lucas 3 [2, 3, 5, 5, 19, 19, 21419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr19, pr19, pr21419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item692134436290614181 : Extra.Classified 692134436290614181 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [2087, 285937, 1159838851] ⟨pr2087, pr285937, pr1159838851, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr193357 : Nat.Prime 193357 := 
  lucas 2 [2, 2, 3, 3, 41, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr400103972251 : Nat.Prime 400103972251 := 
  lucas 2 [2, 3, 5, 5, 5, 31, 89, 193357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr31, pr89, pr193357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item693188534108274779 : Extra.Classified 693188534108274779 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 17, 23, 211, 400103972251] ⟨pr3, pr7, pr17, pr23, pr211, pr400103972251, trivial⟩ (by decide +kernel)⟩
theorem pr42283 : Nat.Prime 42283 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 3, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr10457 : Nat.Prime 10457 := 
  lucas 3 [2, 2, 2, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr53549 : Nat.Prime 53549 := 
  lucas 2 [2, 2, 11, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107099 : Nat.Prime 107099 := 
  lucas 2 [2, 53549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11199342431 : Nat.Prime 11199342431 := 
  lucas 7 [2, 5, 10457, 107099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr10457, pr107099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr693265189358600473 : Nat.Prime 693265189358600473 := 
  lucas 5 [2, 2, 2, 3, 61, 42283, 11199342431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr61, pr42283, pr11199342431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item693265189358600489 : Extra.Classified 693265189358600489 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [693265189358600473] ⟨pr693265189358600473, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr26731 : Nat.Prime 26731 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr11329 : Nat.Prime 11329 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr128532013943 : Nat.Prime 128532013943 := 
  lucas 5 [2, 2347, 2417, 11329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2347, pr2417, pr11329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257064027887 : Nat.Prime 257064027887 := 
  lucas 5 [2, 128532013943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr128532013943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item694029431474187113 : Extra.Classified 694029431474187113 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [101, 26731, 257064027887] ⟨pr101, pr26731, pr257064027887, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr305069 : Nat.Prime 305069 := 
  lucas 2 [2, 2, 53, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr54718519 : Nat.Prime 54718519 := 
  lucas 6 [2, 3, 19, 23, 41, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23, pr41, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8426651927 : Nat.Prime 8426651927 := 
  lucas 7 [2, 7, 11, 54718519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr54718519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2275196020291 : Nat.Prime 2275196020291 := 
  lucas 3 [2, 3, 3, 3, 5, 8426651927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr8426651927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item694091774714155087 : Extra.Classified 694091774714155087 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [305069, 2275196020291] ⟨pr305069, pr2275196020291, trivial⟩ (by decide +kernel)⟩
theorem pr7159 : Nat.Prime 7159 := by norm_num
theorem pr12184619 : Nat.Prime 12184619 := 
  lucas 2 [2, 23, 37, 7159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr37, pr7159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1173583 : Nat.Prime 1173583 := 
  lucas 3 [2, 3, 3, 3, 103, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr103, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1356661949 : Nat.Prime 1356661949 := 
  lucas 2 [2, 2, 17, 17, 1173583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr17, pr1173583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56979801859 : Nat.Prime 56979801859 := 
  lucas 2 [2, 3, 7, 1356661949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1356661949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item694277176347406849 : Extra.Classified 694277176347406849 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [12184619, 56979801859] ⟨pr12184619, pr56979801859, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr647617 : Nat.Prime 647617 := 
  lucas 15 [2, 2, 2, 2, 2, 2, 3, 3373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7311595931 : Nat.Prime 7311595931 := 
  lucas 2 [2, 5, 1129, 647617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1129, pr647617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43343140678969 : Nat.Prime 43343140678969 := 
  lucas 7 [2, 2, 2, 3, 13, 19, 7311595931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr19, pr7311595931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr694790545083873071 : Nat.Prime 694790545083873071 := 
  lucas 7 [2, 5, 7, 229, 43343140678969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr229, pr43343140678969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item694790545083873583 : Extra.Classified 694790545083873583 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [694790545083873071] ⟨pr694790545083873071, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr36061 : Nat.Prime 36061 := 
  lucas 2 [2, 2, 3, 5, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr187316702977 : Nat.Prime 187316702977 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 131, 197, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr131, pr197, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item695747245483520507 : Extra.Classified 695747245483520507 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [103, 36061, 187316702977] ⟨pr103, pr36061, pr187316702977, trivial⟩ (by decide +kernel)⟩
theorem pr13367 : Nat.Prime 13367 := 
  lucas 5 [2, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3673 : Nat.Prime 3673 := by norm_num
theorem pr1328950169 : Nat.Prime 1328950169 := 
  lucas 3 [2, 2, 2, 7, 7, 13, 71, 3673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7, pr13, pr71, pr3673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10421627225299 : Nat.Prime 10421627225299 := 
  lucas 2 [2, 3, 1307, 1328950169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1307, pr1328950169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item696529455602858921 : Extra.Classified 696529455602858921 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 13367, 10421627225299] ⟨pr5, pr13367, pr10421627225299, trivial⟩ (by decide +kernel)⟩
theorem pr52807 : Nat.Prime 52807 := 
  lucas 5 [2, 3, 13, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr17959 : Nat.Prime 17959 := 
  lucas 6 [2, 3, 41, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9483609131 : Nat.Prime 9483609131 := 
  lucas 6 [2, 5, 17959, 52807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17959, pr52807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1763951298367 : Nat.Prime 1763951298367 := 
  lucas 3 [2, 3, 31, 9483609131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr9483609131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139405071109944011 : Nat.Prime 139405071109944011 := 
  lucas 10 [2, 5, 7, 1129, 1763951298367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr1129, pr1763951298367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item697025355549720059 : Extra.Classified 697025355549720059 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 139405071109944011] ⟨pr5, pr139405071109944011, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr2922641 : Nat.Prime 2922641 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 17, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr17, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6131 : Nat.Prime 6131 := by norm_num
theorem pr196193 : Nat.Prime 196193 := 
  lucas 3 [2, 2, 2, 2, 2, 6131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr6131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1177159 : Nat.Prime 1177159 := 
  lucas 3 [2, 3, 196193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr196193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35314771 : Nat.Prime 35314771 := 
  lucas 7 [2, 3, 5, 1177159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1177159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item697199745992075321 : Extra.Classified 697199745992075321 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 7, 193, 2922641, 35314771] ⟨pr5, pr7, pr193, pr2922641, pr35314771, trivial⟩ (by decide +kernel)⟩
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr17041729 : Nat.Prime 17041729 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 3, 11, 8069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr8069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr18427 : Nat.Prime 18427 := 
  lucas 2 [2, 3, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1605310830726697 : Nat.Prime 1605310830726697 := 
  lucas 5 [2, 2, 2, 3, 3, 71, 18427, 17041729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71, pr18427, pr17041729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item698310211366117291 : Extra.Classified 698310211366117291 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 29, 1605310830726697] ⟨pr3, pr5, pr29, pr1605310830726697, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr101477 : Nat.Prime 101477 := 
  lucas 2 [2, 2, 23, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19237 : Nat.Prime 19237 := 
  lucas 2 [2, 2, 3, 7, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr398231061997 : Nat.Prime 398231061997 := 
  lucas 2 [2, 2, 3, 17, 19237, 101477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr19237, pr101477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item698881575717566129 : Extra.Classified 698881575717566129 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 373, 941, 398231061997] ⟨pr5, pr373, pr941, pr398231061997, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [686676053395748459, 687483491385547991, 688430554365284707, 688480684012019441, 688885809196146923, 689376311749053427, 690357605805754807, 690748055020154623, 690791321895552607, 690941544129820307, 691950834241416733, 692134436290614181, 693188534108274779, 693265189358600489, 694029431474187113, 694091774714155087, 694277176347406849, 694790545083873583, 695747245483520507, 696529455602858921, 697025355549720059, 697199745992075321, 698310211366117291, 698881575717566129]
theorem checked : Safe Extra.Classified entries :=
  cons item686676053395748459 (
  cons item687483491385547991 (
  cons item688430554365284707 (
  cons item688480684012019441 (
  cons item688885809196146923 (
  cons item689376311749053427 (
  cons item690357605805754807 (
  cons item690748055020154623 (
  cons item690791321895552607 (
  cons item690941544129820307 (
  cons item691950834241416733 (
  cons item692134436290614181 (
  cons item693188534108274779 (
  cons item693265189358600489 (
  cons item694029431474187113 (
  cons item694091774714155087 (
  cons item694277176347406849 (
  cons item694790545083873583 (
  cons item695747245483520507 (
  cons item696529455602858921 (
  cons item697025355549720059 (
  cons item697199745992075321 (
  cons item698310211366117291 (
  cons item698881575717566129 (nil))))))))))))))))))))))))
end Sieve.Check15b32
