import Extra
namespace Sieve.Check15b48
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr36899 : Nat.Prime 36899 := 
  lucas 2 [2, 19, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr306749 : Nat.Prime 306749 := 
  lucas 2 [2, 2, 13, 17, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8353087912261789 : Nat.Prime 8353087912261789 := 
  lucas 2 [2, 2, 3, 89, 691, 36899, 306749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr691, pr36899, pr306749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item927192758261058587 : Extra.Classified 927192758261058587 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 37, 8353087912261789] ⟨pr3, pr37, pr8353087912261789, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr60943 : Nat.Prime 60943 := 
  lucas 5 [2, 3, 7, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr17467501 : Nat.Prime 17467501 := 
  lucas 10 [2, 2, 3, 5, 5, 5, 5, 17, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr17, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item927949074557846699 : Extra.Classified 927949074557846699 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 313, 557, 60943, 17467501] ⟨pr5, pr313, pr557, pr60943, pr17467501, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr16631 : Nat.Prime 16631 := 
  lucas 19 [2, 5, 1663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr299359 : Nat.Prime 299359 := 
  lucas 6 [2, 3, 3, 16631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr16631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr55362919 : Nat.Prime 55362919 := 
  lucas 3 [2, 3, 13, 601, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr601, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item928921827874954153 : Extra.Classified 928921827874954153 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 17, 157, 299359, 55362919] ⟨pr3, pr7, pr17, pr157, pr299359, pr55362919, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1178767 : Nat.Prime 1178767 := 
  lucas 3 [2, 3, 3, 3, 83, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr83, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr867572513 : Nat.Prime 867572513 := 
  lucas 3 [2, 2, 2, 2, 2, 23, 1178767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr23, pr1178767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229039143433 : Nat.Prime 229039143433 := 
  lucas 5 [2, 2, 2, 3, 11, 867572513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr867572513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr133019063331583411 : Nat.Prime 133019063331583411 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 5, 239, 229039143433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr239, pr229039143433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item931133443321084133 : Extra.Classified 931133443321084133 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 133019063331583411] ⟨pr7, pr133019063331583411, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr41777 : Nat.Prime 41777 := 
  lucas 3 [2, 2, 2, 2, 7, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751987 : Nat.Prime 751987 := 
  lucas 2 [2, 3, 3, 41777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37651989091 : Nat.Prime 37651989091 := 
  lucas 3 [2, 3, 5, 1669, 751987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1669, pr751987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item932385054077877577 : Extra.Classified 932385054077877577 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 257, 2753, 37651989091] ⟨pr5, pr7, pr257, pr2753, pr37651989091, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11681 : Nat.Prime 11681 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr189139 : Nat.Prime 189139 := 
  lucas 10 [2, 3, 29, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13618009 : Nat.Prime 13618009 := 
  lucas 7 [2, 2, 2, 3, 3, 189139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr189139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54472037 : Nat.Prime 54472037 := 
  lucas 2 [2, 2, 13618009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13618009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44430708981148117 : Nat.Prime 44430708981148117 := 
  lucas 2 [2, 2, 3, 11, 23, 23, 11681, 54472037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr23, pr23, pr11681, pr54472037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item933044888604110521 : Extra.Classified 933044888604110521 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 44430708981148117] ⟨pr3, pr7, pr44430708981148117, trivial⟩ (by decide +kernel)⟩
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr25755781 : Nat.Prime 25755781 := 
  lucas 2 [2, 2, 3, 5, 197, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr197, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr25349 : Nat.Prime 25349 := 
  lucas 2 [2, 2, 6337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1035050369 : Nat.Prime 1035050369 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 11, 29, 25349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr29, pr25349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item933048571977661871 : Extra.Classified 933048571977661871 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 25755781, 1035050369] ⟨pr5, pr7, pr25755781, pr1035050369, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr21817 : Nat.Prime 21817 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr218171 : Nat.Prime 218171 := 
  lucas 2 [2, 5, 21817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr21817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr436343 : Nat.Prime 436343 := 
  lucas 5 [2, 218171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr218171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1775916011 : Nat.Prime 1775916011 := 
  lucas 2 [2, 5, 11, 37, 436343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr37, pr436343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item933654535478464207 : Extra.Classified 933654535478464207 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 13, 61, 67, 1979, 1775916011] ⟨pr5, pr13, pr61, pr67, pr1979, pr1775916011, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr47559289 : Nat.Prime 47559289 := 
  lucas 13 [2, 2, 2, 3, 7, 131, 2161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr131, pr2161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr240269528029 : Nat.Prime 240269528029 := 
  lucas 2 [2, 2, 3, 421, 47559289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr421, pr47559289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2883234336349 : Nat.Prime 2883234336349 := 
  lucas 7 [2, 2, 3, 240269528029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr240269528029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr133476450366940607 : Nat.Prime 133476450366940607 := 
  lucas 5 [2, 79, 293, 2883234336349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr293, pr2883234336349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item934335152568617017 : Extra.Classified 934335152568617017 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [7, 133476450366940607] ⟨pr7, pr133476450366940607, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr19289 : Nat.Prime 19289 := 
  lucas 3 [2, 2, 2, 2411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617249 : Nat.Prime 617249 := 
  lucas 3 [2, 2, 2, 2, 2, 19289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr5839 : Nat.Prime 5839 := by norm_num
theorem pr2067007 : Nat.Prime 2067007 := 
  lucas 3 [2, 3, 59, 5839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr5839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr504577078771 : Nat.Prime 504577078771 := 
  lucas 10 [2, 3, 5, 79, 103, 2067007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr79, pr103, pr2067007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item934349091882962953 : Extra.Classified 934349091882962953 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 617249, 504577078771] ⟨pr3, pr617249, pr504577078771, trivial⟩ (by decide +kernel)⟩
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr940201 : Nat.Prime 940201 := 
  lucas 7 [2, 2, 2, 3, 5, 5, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr7691 : Nat.Prime 7691 := by norm_num
theorem pr46147 : Nat.Prime 46147 := 
  lucas 2 [2, 3, 7691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19502091377 : Nat.Prime 19502091377 := 
  lucas 3 [2, 2, 2, 2, 61, 433, 46147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr61, pr433, pr46147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item935130176552089723 : Extra.Classified 935130176552089723 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 940201, 19502091377] ⟨pr3, pr17, pr940201, pr19502091377, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr6473 : Nat.Prime 6473 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr321943183 : Nat.Prime 321943183 := 
  lucas 7 [2, 3, 11, 19, 139, 1847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr139, pr1847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37510888024063 : Nat.Prime 37510888024063 := 
  lucas 3 [2, 3, 3, 6473, 321943183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6473, pr321943183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item936084210640508549 : Extra.Classified 936084210640508549 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 23, 31, 37510888024063] ⟨pr5, pr7, pr23, pr31, pr37510888024063, trivial⟩ (by decide +kernel)⟩
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr148949 : Nat.Prime 148949 := 
  lucas 2 [2, 2, 23, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2085287 : Nat.Prime 2085287 := 
  lucas 5 [2, 7, 148949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr148949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16682297 : Nat.Prime 16682297 := 
  lucas 3 [2, 2, 2, 2085287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2085287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr110477 : Nat.Prime 110477 := 
  lucas 2 [2, 2, 71, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9942931 : Nat.Prime 9942931 := 
  lucas 2 [2, 3, 3, 5, 110477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr110477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119315173 : Nat.Prime 119315173 := 
  lucas 5 [2, 2, 3, 9942931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr9942931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item937502492871011467 : Extra.Classified 937502492871011467 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 157, 16682297, 119315173] ⟨pr3, pr157, pr16682297, pr119315173, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr84377 : Nat.Prime 84377 := 
  lucas 3 [2, 2, 2, 53, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr53, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8231 : Nat.Prime 8231 := by norm_num
theorem pr40281411047 : Nat.Prime 40281411047 := 
  lucas 5 [2, 29, 8231, 84377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr8231, pr84377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr937821580517848063 : Nat.Prime 937821580517848063 := 
  lucas 11 [2, 3, 97, 109, 367, 40281411047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr109, pr367, pr40281411047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item937821580517849087 : Extra.Classified 937821580517849087 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [937821580517848063] ⟨pr937821580517848063, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr549474181 : Nat.Prime 549474181 := 
  lucas 2 [2, 2, 3, 5, 47, 271, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr47, pr271, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3323 : Nat.Prime 3323 := by norm_num
theorem pr405407 : Nat.Prime 405407 := 
  lucas 5 [2, 61, 3323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr3323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr312755993732520469 : Nat.Prime 312755993732520469 := 
  lucas 6 [2, 2, 3, 3, 3, 13, 405407, 549474181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr405407, pr549474181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item938267981197561471 : Extra.Classified 938267981197561471 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 312755993732520469] ⟨pr3, pr312755993732520469, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr4019 : Nat.Prime 4019 := by norm_num
theorem pr152723 : Nat.Prime 152723 := 
  lucas 2 [2, 19, 4019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr4019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr624983 : Nat.Prime 624983 := 
  lucas 5 [2, 211, 1481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr211, pr1481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr926224807 : Nat.Prime 926224807 := 
  lucas 3 [2, 3, 13, 19, 624983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr19, pr624983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item938559440008423991 : Extra.Classified 938559440008423991 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 1327, 152723, 926224807] ⟨pr5, pr1327, pr152723, pr926224807, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43051 : Nat.Prime 43051 := 
  lucas 2 [2, 3, 5, 5, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr11489 : Nat.Prime 11489 := 
  lucas 3 [2, 2, 2, 2, 2, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr666063287 : Nat.Prime 666063287 := 
  lucas 5 [2, 7, 41, 101, 11489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr101, pr11489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57281442683 : Nat.Prime 57281442683 := 
  lucas 2 [2, 43, 666063287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr666063287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item939554911188362389 : Extra.Classified 939554911188362389 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 127, 43051, 57281442683] ⟨pr3, pr127, pr43051, pr57281442683, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr61129 : Nat.Prime 61129 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27508051 : Nat.Prime 27508051 := 
  lucas 10 [2, 3, 3, 5, 5, 61129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr61129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr443849383 : Nat.Prime 443849383 := 
  lucas 3 [2, 3, 3, 3, 3, 31, 31, 2851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr31, pr31, pr2851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item940126222718955049 : Extra.Classified 940126222718955049 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 27508051, 443849383] ⟨pr7, pr11, pr27508051, pr443849383, trivial⟩ (by decide +kernel)⟩
theorem pr72497 : Nat.Prime 72497 := 
  lucas 5 [2, 2, 2, 2, 23, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701770961 : Nat.Prime 701770961 := 
  lucas 7 [2, 2, 2, 2, 5, 11, 11, 72497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr11, pr72497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645629284121 : Nat.Prime 645629284121 := 
  lucas 3 [2, 2, 2, 5, 23, 701770961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr701770961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2002742039343343 : Nat.Prime 2002742039343343 := 
  lucas 5 [2, 3, 11, 47, 645629284121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr47, pr645629284121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr188257751698274243 : Nat.Prime 188257751698274243 := 
  lucas 2 [2, 47, 2002742039343343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr2002742039343343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item941288758491372239 : Extra.Classified 941288758491372239 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 188257751698274243] ⟨pr5, pr188257751698274243, trivial⟩ (by decide +kernel)⟩
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr7489 : Nat.Prime 7489 := by norm_num
theorem pr988549 : Nat.Prime 988549 := 
  lucas 2 [2, 2, 3, 11, 7489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr7489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14671000350257 : Nat.Prime 14671000350257 := 
  lucas 3 [2, 2, 2, 2, 239, 3881, 988549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr239, pr3881, pr988549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item942802495508565623 : Extra.Classified 942802495508565623 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 31, 691, 14671000350257] ⟨pr3, pr31, pr691, pr14671000350257, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr3783237637 : Nat.Prime 3783237637 := 
  lucas 2 [2, 2, 3, 79, 991, 4027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr79, pr991, pr4027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr41381053273507 : Nat.Prime 41381053273507 := 
  lucas 2 [2, 3, 1823, 3783237637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1823, pr3783237637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item943115585156498549 : Extra.Classified 943115585156498549 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 71, 107, 41381053273507] ⟨pr3, pr71, pr107, pr41381053273507, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr5807 : Nat.Prime 5807 := by norm_num
theorem pr220667 : Nat.Prime 220667 := 
  lucas 2 [2, 19, 5807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr5807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1788221 : Nat.Prime 1788221 := 
  lucas 3 [2, 2, 5, 7, 53, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr53, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57223073 : Nat.Prime 57223073 := 
  lucas 3 [2, 2, 2, 2, 2, 1788221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1788221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item945565901196411217 : Extra.Classified 945565901196411217 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 109, 229, 220667, 57223073] ⟨pr3, pr109, pr229, pr220667, pr57223073, trivial⟩ (by decide +kernel)⟩
theorem pr70183 : Nat.Prime 70183 := 
  lucas 3 [2, 3, 3, 7, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr245103740417 : Nat.Prime 245103740417 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 359, 70183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr359, pr70183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1960829923337 : Nat.Prime 1960829923337 := 
  lucas 3 [2, 2, 2, 245103740417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr245103740417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15686639386697 : Nat.Prime 15686639386697 := 
  lucas 3 [2, 2, 2, 1960829923337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1960829923337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55624823265227563 : Nat.Prime 55624823265227563 := 
  lucas 7 [2, 3, 3, 197, 15686639386697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr197, pr15686639386697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item945621995508868603 : Extra.Classified 945621995508868603 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 55624823265227563] ⟨pr17, pr55624823265227563, trivial⟩ (by decide +kernel)⟩
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr308521 : Nat.Prime 308521 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr356650277 : Nat.Prime 356650277 := 
  lucas 2 [2, 2, 17, 17, 308521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr17, pr308521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8353 : Nat.Prime 8353 := by norm_num
theorem pr133649 : Nat.Prime 133649 := 
  lucas 3 [2, 2, 2, 2, 8353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr267299 : Nat.Prime 267299 := 
  lucas 2 [2, 133649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr133649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr884225093 : Nat.Prime 884225093 := 
  lucas 2 [2, 2, 827, 267299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr827, pr267299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item946077373046402291 : Extra.Classified 946077373046402291 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 356650277, 884225093] ⟨pr3, pr356650277, pr884225093, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [927192758261058587, 927949074557846699, 928921827874954153, 931133443321084133, 932385054077877577, 933044888604110521, 933048571977661871, 933654535478464207, 934335152568617017, 934349091882962953, 935130176552089723, 936084210640508549, 937502492871011467, 937821580517849087, 938267981197561471, 938559440008423991, 939554911188362389, 940126222718955049, 941288758491372239, 942802495508565623, 943115585156498549, 945565901196411217, 945621995508868603, 946077373046402291]
theorem checked : Safe Extra.Classified entries :=
  cons item927192758261058587 (
  cons item927949074557846699 (
  cons item928921827874954153 (
  cons item931133443321084133 (
  cons item932385054077877577 (
  cons item933044888604110521 (
  cons item933048571977661871 (
  cons item933654535478464207 (
  cons item934335152568617017 (
  cons item934349091882962953 (
  cons item935130176552089723 (
  cons item936084210640508549 (
  cons item937502492871011467 (
  cons item937821580517849087 (
  cons item938267981197561471 (
  cons item938559440008423991 (
  cons item939554911188362389 (
  cons item940126222718955049 (
  cons item941288758491372239 (
  cons item942802495508565623 (
  cons item943115585156498549 (
  cons item945565901196411217 (
  cons item945621995508868603 (
  cons item946077373046402291 (nil))))))))))))))))))))))))
end Sieve.Check15b48
