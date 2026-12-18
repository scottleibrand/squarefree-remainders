import Extra
namespace Sieve.Check15b17
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr885713 : Nat.Prime 885713 := 
  lucas 3 [2, 2, 2, 2, 197, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr197, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr11069 : Nat.Prime 11069 := 
  lucas 2 [2, 2, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr996211 : Nat.Prime 996211 := 
  lucas 2 [2, 3, 3, 5, 11069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr14690127407 : Nat.Prime 14690127407 := 
  lucas 5 [2, 73, 101, 996211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr101, pr996211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item455393288561266687 : Extra.Classified 455393288561266687 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 885713, 14690127407] ⟨pr5, pr7, pr885713, pr14690127407, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr45403 : Nat.Prime 45403 := 
  lucas 3 [2, 3, 7, 23, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr23, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr49417 : Nat.Prime 49417 := 
  lucas 5 [2, 2, 2, 3, 29, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr29, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item455609696799602459 : Extra.Classified 455609696799602459 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 223, 433, 701, 45403, 49417] ⟨pr3, pr223, pr433, pr701, pr45403, pr49417, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr15017 : Nat.Prime 15017 := 
  lucas 3 [2, 2, 2, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr3096257 : Nat.Prime 3096257 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 101, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr101, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr154812851 : Nat.Prime 154812851 := 
  lucas 2 [2, 5, 5, 3096257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr3096257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr12340168889042837 : Nat.Prime 12340168889042837 := 
  lucas 2 [2, 2, 1327, 15017, 154812851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1327, pr15017, pr154812851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item456586248894584971 : Extra.Classified 456586248894584971 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [37, 12340168889042837] ⟨pr37, pr12340168889042837, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11145230521 : Nat.Prime 11145230521 := 
  lucas 11 [2, 2, 2, 3, 5, 19, 23, 283, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr19, pr23, pr283, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item456751418696599007 : Extra.Classified 456751418696599007 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [31, 599, 2207, 11145230521] ⟨pr31, pr599, pr2207, pr11145230521, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr13513 : Nat.Prime 13513 := 
  lucas 5 [2, 2, 2, 3, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr118037 : Nat.Prime 118037 := 
  lucas 2 [2, 2, 23, 1283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr1283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2832889 : Nat.Prime 2832889 := 
  lucas 7 [2, 2, 2, 3, 118037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr118037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr11057 : Nat.Prime 11057 := 
  lucas 3 [2, 2, 2, 2, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr398053 : Nat.Prime 398053 := 
  lucas 2 [2, 2, 3, 3, 11057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3980531 : Nat.Prime 3980531 := 
  lucas 2 [2, 5, 398053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr398053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item457134080301267833 : Extra.Classified 457134080301267833 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 13513, 2832889, 3980531] ⟨pr3, pr13513, pr2832889, pr3980531, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr376853 : Nat.Prime 376853 := 
  lucas 2 [2, 2, 7, 43, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr43, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr118081 : Nat.Prime 118081 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3306269 : Nat.Prime 3306269 := 
  lucas 2 [2, 2, 7, 118081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr118081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item457155334812530587 : Extra.Classified 457155334812530587 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 11, 953, 376853, 3306269] ⟨pr5, pr7, pr11, pr953, pr376853, pr3306269, trivial⟩ (by decide +kernel)⟩
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr98473217 : Nat.Prime 98473217 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 109, 3529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr109, pr3529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr99251 : Nat.Prime 99251 := 
  lucas 10 [2, 5, 5, 5, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr794009 : Nat.Prime 794009 := 
  lucas 3 [2, 2, 2, 99251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr99251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1588019 : Nat.Prime 1588019 := 
  lucas 2 [2, 794009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr794009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr193738319 : Nat.Prime 193738319 := 
  lucas 11 [2, 61, 1588019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr1588019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457872852674453353 : Nat.Prime 457872852674453353 := 
  lucas 5 [2, 2, 2, 3, 98473217, 193738319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr98473217, pr193738319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item457872852674453609 : Extra.Classified 457872852674453609 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [457872852674453353] ⟨pr457872852674453353, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr4111819 : Nat.Prime 4111819 := 
  lucas 2 [2, 3, 607, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr607, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr17071661 : Nat.Prime 17071661 := 
  lucas 2 [2, 2, 5, 409, 2087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr409, pr2087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item458447333380735637 : Extra.Classified 458447333380735637 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 311, 4111819, 17071661] ⟨pr3, pr7, pr311, pr4111819, pr17071661, trivial⟩ (by decide +kernel)⟩
theorem pr18313 : Nat.Prime 18313 := 
  lucas 10 [2, 2, 2, 3, 7, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7911217 : Nat.Prime 7911217 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 18313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr18313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79112171 : Nat.Prime 79112171 := 
  lucas 2 [2, 5, 7911217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7911217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3912899 : Nat.Prime 3912899 := 
  lucas 2 [2, 11, 11, 19, 23, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr19, pr23, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31303193 : Nat.Prime 31303193 := 
  lucas 3 [2, 2, 2, 3912899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3912899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1940797967 : Nat.Prime 1940797967 := 
  lucas 5 [2, 31, 31303193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr31303193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item460622221925269583 : Extra.Classified 460622221925269583 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 79112171, 1940797967] ⟨pr3, pr79112171, pr1940797967, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr3089 : Nat.Prime 3089 := by norm_num
theorem pr16779449 : Nat.Prime 16779449 := 
  lucas 3 [2, 2, 2, 7, 97, 3089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr97, pr3089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr234912287 : Nat.Prime 234912287 := 
  lucas 5 [2, 7, 16779449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr16779449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr653707501 : Nat.Prime 653707501 := 
  lucas 2 [2, 2, 3, 5, 5, 5, 5, 43, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr43, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item460691772266896409 : Extra.Classified 460691772266896409 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 234912287, 653707501] ⟨pr3, pr234912287, pr653707501, trivial⟩ (by decide +kernel)⟩
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr40169 : Nat.Prime 40169 := 
  lucas 3 [2, 2, 2, 5021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr614103673 : Nat.Prime 614103673 := 
  lucas 11 [2, 2, 2, 3, 7, 7, 13, 40169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr13, pr40169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6404035225413673 : Nat.Prime 6404035225413673 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 7, 11, 11, 19, 614103673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr11, pr11, pr19, pr614103673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461090536229784457 : Nat.Prime 461090536229784457 := 
  lucas 5 [2, 2, 2, 3, 3, 6404035225413673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr6404035225413673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item461090536229784521 : Extra.Classified 461090536229784521 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [461090536229784457] ⟨pr461090536229784457, trivial⟩ (by decide +kernel)⟩
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr183409273 : Nat.Prime 183409273 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 349, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr349, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr5147 : Nat.Prime 5147 := by norm_num
theorem pr359281189 : Nat.Prime 359281189 := 
  lucas 6 [2, 2, 3, 3, 7, 277, 5147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr277, pr5147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item461268511739459183 : Extra.Classified 461268511739459183 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 183409273, 359281189] ⟨pr7, pr183409273, pr359281189, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr3221 : Nat.Prime 3221 := by norm_num
theorem pr1842413 : Nat.Prime 1842413 := 
  lucas 2 [2, 2, 11, 13, 3221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr3221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr142903 : Nat.Prime 142903 := 
  lucas 3 [2, 3, 3, 17, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1930942053782627 : Nat.Prime 1930942053782627 := 
  lucas 2 [2, 19, 193, 142903, 1842413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr193, pr142903, pr1842413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item461495150854064237 : Extra.Classified 461495150854064237 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [239, 1930942053782627] ⟨pr239, pr1930942053782627, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr2992081 : Nat.Prime 2992081 := 
  lucas 23 [2, 2, 2, 2, 3, 5, 7, 13, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr13, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr57179 : Nat.Prime 57179 := 
  lucas 2 [2, 11, 23, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr37591 : Nat.Prime 37591 := 
  lucas 6 [2, 3, 5, 7, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr451093 : Nat.Prime 451093 := 
  lucas 5 [2, 2, 3, 37591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr154758279883 : Nat.Prime 154758279883 := 
  lucas 2 [2, 3, 57179, 451093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr57179, pr451093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item463049308830622907 : Extra.Classified 463049308830622907 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [2992081, 154758279883] ⟨pr2992081, pr154758279883, trivial⟩ (by decide +kernel)⟩
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr2933731 : Nat.Prime 2933731 := 
  lucas 10 [2, 3, 3, 5, 37, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr37, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26449 : Nat.Prime 26449 := 
  lucas 7 [2, 2, 2, 2, 3, 19, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr424347757 : Nat.Prime 424347757 := 
  lucas 2 [2, 2, 3, 7, 191, 26449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr191, pr26449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1697391029 : Nat.Prime 1697391029 := 
  lucas 2 [2, 2, 424347757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr424347757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item463111047323625523 : Extra.Classified 463111047323625523 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 2933731, 1697391029] ⟨pr3, pr31, pr2933731, pr1697391029, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr264139 : Nat.Prime 264139 := 
  lucas 7 [2, 3, 7, 19, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr188066969 : Nat.Prime 188066969 := 
  lucas 3 [2, 2, 2, 89, 264139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr264139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376133939 : Nat.Prime 376133939 := 
  lucas 2 [2, 188066969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr188066969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr4891519 : Nat.Prime 4891519 := 
  lucas 3 [2, 3, 3, 331, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr331, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66235187129880277 : Nat.Prime 66235187129880277 := 
  lucas 2 [2, 2, 3, 3, 4891519, 376133939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr4891519, pr376133939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item463646309909178323 : Extra.Classified 463646309909178323 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 66235187129880277] ⟨pr7, pr66235187129880277, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr32159 : Nat.Prime 32159 := 
  lucas 7 [2, 7, 2297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28483483573 : Nat.Prime 28483483573 := 
  lucas 6 [2, 2, 3, 3, 3, 59, 139, 32159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr59, pr139, pr32159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item463765088769811859 : Extra.Classified 463765088769811859 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 7, 173, 2689, 28483483573] ⟨pr5, pr7, pr173, pr2689, pr28483483573, trivial⟩ (by decide +kernel)⟩
theorem pr6607 : Nat.Prime 6607 := by norm_num
theorem pr115345007 : Nat.Prime 115345007 := 
  lucas 7 [2, 7, 29, 43, 6607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr43, pr6607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr249863 : Nat.Prime 249863 := 
  lucas 5 [2, 271, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr271, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2998357 : Nat.Prime 2998357 := 
  lucas 6 [2, 2, 3, 249863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr249863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1343263937 : Nat.Prime 1343263937 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 2998357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr2998357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item464816364648338189 : Extra.Classified 464816364648338189 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 115345007, 1343263937] ⟨pr3, pr115345007, pr1343263937, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr23131 : Nat.Prime 23131 := 
  lucas 3 [2, 3, 3, 5, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr38501 : Nat.Prime 38501 := 
  lucas 2 [2, 2, 5, 5, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr52218983303 : Nat.Prime 52218983303 := 
  lucas 5 [2, 359, 1889, 38501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr359, pr1889, pr38501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item465032761570951807 : Extra.Classified 465032761570951807 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 11, 23131, 52218983303] ⟨pr5, pr7, pr11, pr23131, pr52218983303, trivial⟩ (by decide +kernel)⟩
theorem pr4219 : Nat.Prime 4219 := by norm_num
theorem pr22937 : Nat.Prime 22937 := 
  lucas 3 [2, 2, 2, 47, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137623 : Nat.Prime 137623 := 
  lucas 5 [2, 3, 22937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr22937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9290102993 : Nat.Prime 9290102993 := 
  lucas 3 [2, 2, 2, 2, 4219, 137623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr4219, pr137623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr19709 : Nat.Prime 19709 := 
  lucas 2 [2, 2, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39419 : Nat.Prime 39419 := 
  lucas 2 [2, 19709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78839 : Nat.Prime 78839 := 
  lucas 13 [2, 39419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157679 : Nat.Prime 157679 := 
  lucas 7 [2, 78839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr78839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155274539882324183 : Nat.Prime 155274539882324183 := 
  lucas 5 [2, 53, 157679, 9290102993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr157679, pr9290102993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item465823619646972581 : Extra.Classified 465823619646972581 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 155274539882324183] ⟨pr3, pr155274539882324183, trivial⟩ (by decide +kernel)⟩
theorem pr7681 : Nat.Prime 7681 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr14737 : Nat.Prime 14737 := 
  lucas 10 [2, 2, 2, 2, 3, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8663 : Nat.Prime 8663 := by norm_num
theorem pr5883644356267 : Nat.Prime 5883644356267 := 
  lucas 3 [2, 3, 7681, 8663, 14737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7681, pr8663, pr14737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr12590998922411381 : Nat.Prime 12590998922411381 := 
  lucas 2 [2, 2, 5, 107, 5883644356267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr107, pr5883644356267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item465866960129229289 : Extra.Classified 465866960129229289 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [37, 12590998922411381] ⟨pr37, pr12590998922411381, trivial⟩ (by decide +kernel)⟩
theorem pr7741 : Nat.Prime 7741 := by norm_num
theorem pr46447 : Nat.Prime 46447 := 
  lucas 3 [2, 3, 7741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr45343 : Nat.Prime 45343 := 
  lucas 6 [2, 3, 3, 11, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1115075057 : Nat.Prime 1115075057 := 
  lucas 3 [2, 2, 2, 2, 29, 53, 45343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr53, pr45343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item465868061096449117 : Extra.Classified 465868061096449117 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 257, 46447, 1115075057] ⟨pr5, pr7, pr257, pr46447, pr1115075057, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr24509 : Nat.Prime 24509 := 
  lucas 2 [2, 2, 11, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2499919 : Nat.Prime 2499919 := 
  lucas 3 [2, 3, 17, 24509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr24509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9999677 : Nat.Prime 9999677 := 
  lucas 2 [2, 2, 2499919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2499919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr41621 : Nat.Prime 41621 := 
  lucas 3 [2, 2, 5, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249727 : Nat.Prime 249727 := 
  lucas 3 [2, 3, 41621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14983621 : Nat.Prime 14983621 := 
  lucas 2 [2, 2, 3, 5, 249727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr249727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9319812263 : Nat.Prime 9319812263 := 
  lucas 5 [2, 311, 14983621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr311, pr14983621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item465975561653197303 : Extra.Classified 465975561653197303 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 9999677, 9319812263] ⟨pr5, pr9999677, pr9319812263, trivial⟩ (by decide +kernel)⟩
theorem pr2293 : Nat.Prime 2293 := by norm_num
theorem pr11783 : Nat.Prime 11783 := 
  lucas 5 [2, 43, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr164963 : Nat.Prime 164963 := 
  lucas 2 [2, 7, 11783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15836449 : Nat.Prime 15836449 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 164963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr164963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1425280411 : Nat.Prime 1425280411 := 
  lucas 2 [2, 3, 3, 5, 15836449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr15836449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16946584086791 : Nat.Prime 16946584086791 := 
  lucas 7 [2, 5, 29, 41, 1425280411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr41, pr1425280411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr203359009041493 : Nat.Prime 203359009041493 := 
  lucas 6 [2, 2, 3, 16946584086791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr16946584086791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item466302207732144473 : Extra.Classified 466302207732144473 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [2293, 203359009041493] ⟨pr2293, pr203359009041493, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [455393288561266687, 455609696799602459, 456586248894584971, 456751418696599007, 457134080301267833, 457155334812530587, 457872852674453609, 458447333380735637, 460622221925269583, 460691772266896409, 461090536229784521, 461268511739459183, 461495150854064237, 463049308830622907, 463111047323625523, 463646309909178323, 463765088769811859, 464816364648338189, 465032761570951807, 465823619646972581, 465866960129229289, 465868061096449117, 465975561653197303, 466302207732144473]
theorem checked : Safe Extra.Classified entries :=
  cons item455393288561266687 (
  cons item455609696799602459 (
  cons item456586248894584971 (
  cons item456751418696599007 (
  cons item457134080301267833 (
  cons item457155334812530587 (
  cons item457872852674453609 (
  cons item458447333380735637 (
  cons item460622221925269583 (
  cons item460691772266896409 (
  cons item461090536229784521 (
  cons item461268511739459183 (
  cons item461495150854064237 (
  cons item463049308830622907 (
  cons item463111047323625523 (
  cons item463646309909178323 (
  cons item463765088769811859 (
  cons item464816364648338189 (
  cons item465032761570951807 (
  cons item465823619646972581 (
  cons item465866960129229289 (
  cons item465868061096449117 (
  cons item465975561653197303 (
  cons item466302207732144473 (nil))))))))))))))))))))))))
end Sieve.Check15b17
