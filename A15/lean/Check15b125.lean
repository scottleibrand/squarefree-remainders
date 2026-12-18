import Extra
namespace Sieve.Check15b125
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr41959 : Nat.Prime 41959 := 
  lucas 6 [2, 3, 3, 3, 3, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr59917453 : Nat.Prime 59917453 := 
  lucas 2 [2, 2, 3, 7, 17, 41959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr17, pr41959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr3663659 : Nat.Prime 3663659 := 
  lucas 2 [2, 499, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr499, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34335812149 : Nat.Prime 34335812149 := 
  lucas 13 [2, 2, 3, 11, 71, 3663659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr71, pr3663659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2057314410654537521 : Extra.Classified 2057314410654537521 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [59917453, 34335812149] ⟨pr59917453, pr34335812149, trivial⟩ (by decide +kernel)⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr5528863 : Nat.Prime 5528863 := 
  lucas 3 [2, 3, 3, 409, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr409, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217870375379 : Nat.Prime 217870375379 := 
  lucas 2 [2, 17, 19, 61, 5528863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr61, pr5528863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4357407507581 : Nat.Prime 4357407507581 := 
  lucas 2 [2, 2, 5, 217870375379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr217870375379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr740759276288771 : Nat.Prime 740759276288771 := 
  lucas 2 [2, 5, 17, 4357407507581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr4357407507581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1481518552577543 : Nat.Prime 1481518552577543 := 
  lucas 5 [2, 740759276288771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr740759276288771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2057829269530207259 : Extra.Classified 2057829269530207259 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 463, 1481518552577543] ⟨pr3, pr463, pr1481518552577543, trivial⟩ (by decide +kernel)⟩
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr108287 : Nat.Prime 108287 := 
  lucas 5 [2, 29, 1867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr1867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21305034103 : Nat.Prime 21305034103 := 
  lucas 3 [2, 3, 11, 11, 271, 108287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr271, pr108287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr486905249389963 : Nat.Prime 486905249389963 := 
  lucas 22 [2, 3, 13, 293, 21305034103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr293, pr21305034103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2058148489171373617 : Extra.Classified 2058148489171373617 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 1409, 486905249389963] ⟨pr3, pr1409, pr486905249389963, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr11399 : Nat.Prime 11399 := 
  lucas 11 [2, 41, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91193 : Nat.Prime 91193 := 
  lucas 3 [2, 2, 2, 11399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr377011 : Nat.Prime 377011 := 
  lucas 3 [2, 3, 3, 5, 59, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr59, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2262067 : Nat.Prime 2262067 := 
  lucas 3 [2, 3, 377011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr377011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2749 : Nat.Prime 2749 := by norm_num
theorem pr3326291 : Nat.Prime 3326291 := 
  lucas 2 [2, 5, 11, 11, 2749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr2749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2058488582961605771 : Extra.Classified 2058488582961605771 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 91193, 2262067, 3326291] ⟨pr3, pr91193, pr2262067, pr3326291, trivial⟩ (by decide +kernel)⟩
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr507781 : Nat.Prime 507781 := 
  lucas 6 [2, 2, 3, 3, 5, 7, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26404613 : Nat.Prime 26404613 := 
  lucas 2 [2, 2, 13, 507781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr507781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr17268616903 : Nat.Prime 17268616903 := 
  lucas 3 [2, 3, 109, 26404613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr109, pr26404613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4835212732841 : Nat.Prime 4835212732841 := 
  lucas 11 [2, 2, 2, 5, 7, 17268616903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr17268616903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2059321938129716789 : Extra.Classified 2059321938129716789 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 1193, 4835212732841] ⟨pr3, pr7, pr17, pr1193, pr4835212732841, trivial⟩ (by decide +kernel)⟩
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr7331 : Nat.Prime 7331 := by norm_num
theorem pr255361 : Nat.Prime 255361 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr264221 : Nat.Prime 264221 := 
  lucas 3 [2, 2, 5, 11, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134943477563 : Nat.Prime 134943477563 := 
  lucas 2 [2, 255361, 264221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr255361, pr264221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2060650730651898323 : Extra.Classified 2060650730651898323 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [2083, 7331, 134943477563] ⟨pr2083, pr7331, pr134943477563, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr12953 : Nat.Prime 12953 := 
  lucas 3 [2, 2, 2, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr220278719 : Nat.Prime 220278719 := 
  lucas 11 [2, 11, 773, 12953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr773, pr12953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58886157024531607 : Nat.Prime 58886157024531607 := 
  lucas 11 [2, 3, 7, 7, 11, 131, 631, 220278719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr11, pr131, pr631, pr220278719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2061015495858606757 : Extra.Classified 2061015495858606757 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 58886157024531607] ⟨pr5, pr7, pr58886157024531607, trivial⟩ (by decide +kernel)⟩
theorem pr19489 : Nat.Prime 19489 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467737 : Nat.Prime 467737 := 
  lucas 10 [2, 2, 2, 3, 19489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3187 : Nat.Prime 3187 := by norm_num
theorem pr4357 : Nat.Prime 4357 := by norm_num
theorem pr9350123 : Nat.Prime 9350123 := 
  lucas 2 [2, 29, 37, 4357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr37, pr4357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18700247 : Nat.Prime 18700247 := 
  lucas 5 [2, 9350123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9350123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119195374379 : Nat.Prime 119195374379 := 
  lucas 2 [2, 3187, 18700247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3187, pr18700247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2062827212558683999 : Extra.Classified 2062827212558683999 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [37, 467737, 119195374379] ⟨pr37, pr467737, pr119195374379, trivial⟩ (by decide +kernel)⟩
theorem pr5333 : Nat.Prime 5333 := by norm_num
theorem pr10667 : Nat.Prime 10667 := 
  lucas 2 [2, 5333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr10273 : Nat.Prime 10273 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr226007 : Nat.Prime 226007 := 
  lucas 5 [2, 11, 10273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr10273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59665849 : Nat.Prime 59665849 := 
  lucas 17 [2, 2, 2, 3, 11, 226007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr226007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr261336418621 : Nat.Prime 261336418621 := 
  lucas 29 [2, 2, 3, 5, 73, 59665849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr73, pr59665849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2613364186211 : Nat.Prime 2613364186211 := 
  lucas 6 [2, 5, 261336418621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr261336418621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5226728372423 : Nat.Prime 5226728372423 := 
  lucas 5 [2, 2613364186211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2613364186211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2062879927299537473 : Extra.Classified 2062879927299537473 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [37, 10667, 5226728372423] ⟨pr37, pr10667, pr5226728372423, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr24697 : Nat.Prime 24697 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr18713 : Nat.Prime 18713 := 
  lucas 3 [2, 2, 2, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr261983 : Nat.Prime 261983 := 
  lucas 5 [2, 7, 18713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr18713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11003287 : Nat.Prime 11003287 := 
  lucas 3 [2, 3, 7, 261983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr261983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr638190647 : Nat.Prime 638190647 := 
  lucas 5 [2, 29, 11003287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr11003287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2063056198371874483 : Extra.Classified 2063056198371874483 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 23, 271, 24697, 638190647] ⟨pr3, pr7, pr23, pr271, pr24697, pr638190647, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr4091369 : Nat.Prime 4091369 := 
  lucas 3 [2, 2, 2, 137, 3733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr137, pr3733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr17489 : Nat.Prime 17489 := 
  lucas 3 [2, 2, 2, 2, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr200109139 : Nat.Prime 200109139 := 
  lucas 2 [2, 3, 1907, 17489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1907, pr17489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9824643935055493 : Nat.Prime 9824643935055493 := 
  lucas 2 [2, 2, 3, 4091369, 200109139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4091369, pr200109139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58947863610332959 : Nat.Prime 58947863610332959 := 
  lucas 19 [2, 3, 9824643935055493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9824643935055493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2063175226361661757 : Extra.Classified 2063175226361661757 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 58947863610332959] ⟨pr5, pr7, pr58947863610332959, trivial⟩ (by decide +kernel)⟩
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr115301 : Nat.Prime 115301 := 
  lucas 2 [2, 2, 5, 5, 1153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr1153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr10067 : Nat.Prime 10067 := 
  lucas 2 [2, 7, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr334204267 : Nat.Prime 334204267 := 
  lucas 2 [2, 3, 11, 503, 10067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr503, pr10067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30078384031 : Nat.Prime 30078384031 := 
  lucas 12 [2, 3, 3, 5, 334204267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr334204267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2063500315509207073 : Extra.Classified 2063500315509207073 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 17, 115301, 30078384031] ⟨pr5, pr7, pr17, pr115301, pr30078384031, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr17099 : Nat.Prime 17099 := 
  lucas 2 [2, 83, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274627 : Nat.Prime 274627 := 
  lucas 13 [2, 3, 3, 11, 19, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr19, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4969 : Nat.Prime 4969 := by norm_num
theorem pr1299119727977 : Nat.Prime 1299119727977 := 
  lucas 3 [2, 2, 2, 7, 17, 4969, 274627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr17, pr4969, pr274627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2065869285267121303 : Extra.Classified 2065869285267121303 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 17099, 1299119727977] ⟨pr3, pr31, pr17099, pr1299119727977, trivial⟩ (by decide +kernel)⟩
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr26153 : Nat.Prime 26153 := 
  lucas 3 [2, 2, 2, 7, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53117 : Nat.Prime 53117 := 
  lucas 2 [2, 2, 7, 7, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr134333 : Nat.Prime 134333 := 
  lucas 2 [2, 2, 11, 43, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr43, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2066346105254761457 : Extra.Classified 2066346105254761457 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 3691, 26153, 53117, 134333] ⟨pr3, pr3691, pr26153, pr53117, pr134333, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr25999 : Nat.Prime 25999 := 
  lucas 7 [2, 3, 7, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr2245013 : Nat.Prime 2245013 := 
  lucas 2 [2, 2, 7, 11, 37, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr37, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr35413523 : Nat.Prime 35413523 := 
  lucas 2 [2, 71, 113, 2207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr113, pr2207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2067019803461263457 : Extra.Classified 2067019803461263457 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [25999, 2245013, 35413523] ⟨pr25999, pr2245013, pr35413523, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr14831 : Nat.Prime 14831 := 
  lucas 11 [2, 5, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29663 : Nat.Prime 29663 := 
  lucas 5 [2, 14831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41824831 : Nat.Prime 41824831 := 
  lucas 6 [2, 3, 5, 47, 29663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47, pr29663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3600114153157 : Nat.Prime 3600114153157 := 
  lucas 2 [2, 2, 3, 3, 3, 797, 41824831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr797, pr41824831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2068456387038813823 : Extra.Classified 2068456387038813823 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 211, 389, 3600114153157] ⟨pr7, pr211, pr389, pr3600114153157, trivial⟩ (by decide +kernel)⟩
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr10501 : Nat.Prime 10501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr3043069 : Nat.Prime 3043069 := 
  lucas 2 [2, 2, 3, 7, 17, 2131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr17, pr2131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7102523047 : Nat.Prime 7102523047 := 
  lucas 3 [2, 3, 389, 3043069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr389, pr3043069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2069023495483534423 : Extra.Classified 2069023495483534423 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 1321, 10501, 7102523047] ⟨pr3, pr7, pr1321, pr10501, pr7102523047, trivial⟩ (by decide +kernel)⟩
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr185651 : Nat.Prime 185651 := 
  lucas 6 [2, 5, 5, 47, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr47, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16708591 : Nat.Prime 16708591 := 
  lucas 12 [2, 3, 3, 5, 185651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr185651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6115344307 : Nat.Prime 6115344307 := 
  lucas 3 [2, 3, 61, 16708591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr16708591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24461377229 : Nat.Prime 24461377229 := 
  lucas 2 [2, 2, 6115344307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6115344307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66045718518301 : Nat.Prime 66045718518301 := 
  lucas 10 [2, 2, 3, 3, 3, 5, 5, 24461377229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr5, pr24461377229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2069542589770963883 : Extra.Classified 2069542589770963883 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 2089, 66045718518301] ⟨pr3, pr5, pr2089, pr66045718518301, trivial⟩ (by decide +kernel)⟩
theorem pr125441 : Nat.Prime 125441 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2257939 : Nat.Prime 2257939 := 
  lucas 3 [2, 3, 3, 125441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr125441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130960463 : Nat.Prime 130960463 := 
  lucas 5 [2, 29, 2257939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr2257939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4751 : Nat.Prime 4751 := by norm_num
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr929903729 : Nat.Prime 929903729 := 
  lucas 3 [2, 2, 2, 2, 13, 941, 4751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr941, pr4751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2070270589219531087 : Extra.Classified 2070270589219531087 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [17, 130960463, 929903729] ⟨pr17, pr130960463, pr929903729, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr63367 : Nat.Prime 63367 := 
  lucas 3 [2, 3, 59, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253469 : Nat.Prime 253469 := 
  lucas 2 [2, 2, 63367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr63367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60458439757 : Nat.Prime 60458439757 := 
  lucas 2 [2, 2, 3, 11, 13, 139, 253469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr139, pr253469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5807 : Nat.Prime 5807 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr2070682577727166303 : Nat.Prime 2070682577727166303 := 
  lucas 3 [2, 3, 983, 5807, 60458439757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr983, pr5807, pr60458439757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2070682577727182687 : Extra.Classified 2070682577727182687 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [2070682577727166303] ⟨pr2070682577727166303, trivial⟩ (by decide +kernel)⟩
theorem pr8011 : Nat.Prime 8011 := by norm_num
theorem pr5711 : Nat.Prime 5711 := by norm_num
theorem pr11423 : Nat.Prime 11423 := 
  lucas 5 [2, 5711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2558753 : Nat.Prime 2558753 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 11423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr11423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6192182261 : Nat.Prime 6192182261 := 
  lucas 2 [2, 2, 5, 11, 11, 2558753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr11, pr2558753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12384364523 : Nat.Prime 12384364523 := 
  lucas 2 [2, 6192182261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6192182261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173381103323 : Nat.Prime 173381103323 := 
  lucas 2 [2, 7, 12384364523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr12384364523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2070933423912344587 : Extra.Classified 2070933423912344587 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 71, 8011, 173381103323] ⟨pr3, pr7, pr71, pr8011, pr173381103323, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr39563 : Nat.Prime 39563 := 
  lucas 2 [2, 131, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr131, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr326023 : Nat.Prime 326023 := 
  lucas 3 [2, 3, 67, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr32127763 : Nat.Prime 32127763 := 
  lucas 2 [2, 3, 1637, 3271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1637, pr3271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2071991393866541459 : Extra.Classified 2071991393866541459 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 39563, 326023, 32127763] ⟨pr5, pr39563, pr326023, pr32127763, trivial⟩ (by decide +kernel)⟩
theorem pr4111 : Nat.Prime 4111 := by norm_num
theorem pr49333 : Nat.Prime 49333 := 
  lucas 2 [2, 2, 3, 4111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr15149 : Nat.Prime 15149 := 
  lucas 2 [2, 2, 7, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272683 : Nat.Prime 272683 := 
  lucas 2 [2, 3, 3, 15149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr15149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6544393 : Nat.Prime 6544393 := 
  lucas 10 [2, 2, 2, 3, 272683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr272683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143976647 : Nat.Prime 143976647 := 
  lucas 10 [2, 11, 6544393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr6544393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46936386923 : Nat.Prime 46936386923 := 
  lucas 2 [2, 163, 143976647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr143976647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2072383934584761337 : Extra.Classified 2072383934584761337 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 179, 49333, 46936386923] ⟨pr5, pr179, pr49333, pr46936386923, trivial⟩ (by decide +kernel)⟩
theorem pr701443 : Nat.Prime 701443 := 
  lucas 3 [2, 3, 3, 7, 19, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr19, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr141260659709401 : Nat.Prime 141260659709401 := 
  lucas 29 [2, 2, 2, 3, 3, 5, 5, 7, 11, 1453, 701443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, pr11, pr1453, pr701443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2072717659916040937 : Extra.Classified 2072717659916040937 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 67, 73, 141260659709401] ⟨pr3, pr67, pr73, pr141260659709401, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2057314410654537521, 2057829269530207259, 2058148489171373617, 2058488582961605771, 2059321938129716789, 2060650730651898323, 2061015495858606757, 2062827212558683999, 2062879927299537473, 2063056198371874483, 2063175226361661757, 2063500315509207073, 2065869285267121303, 2066346105254761457, 2067019803461263457, 2068456387038813823, 2069023495483534423, 2069542589770963883, 2070270589219531087, 2070682577727182687, 2070933423912344587, 2071991393866541459, 2072383934584761337, 2072717659916040937]
theorem checked : Safe Extra.Classified entries :=
  cons item2057314410654537521 (
  cons item2057829269530207259 (
  cons item2058148489171373617 (
  cons item2058488582961605771 (
  cons item2059321938129716789 (
  cons item2060650730651898323 (
  cons item2061015495858606757 (
  cons item2062827212558683999 (
  cons item2062879927299537473 (
  cons item2063056198371874483 (
  cons item2063175226361661757 (
  cons item2063500315509207073 (
  cons item2065869285267121303 (
  cons item2066346105254761457 (
  cons item2067019803461263457 (
  cons item2068456387038813823 (
  cons item2069023495483534423 (
  cons item2069542589770963883 (
  cons item2070270589219531087 (
  cons item2070682577727182687 (
  cons item2070933423912344587 (
  cons item2071991393866541459 (
  cons item2072383934584761337 (
  cons item2072717659916040937 (nil))))))))))))))))))))))))
end Sieve.Check15b125
