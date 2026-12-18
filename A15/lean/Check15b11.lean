import Extra
namespace Sieve.Check15b11
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr5987 : Nat.Prime 5987 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr6857 : Nat.Prime 6857 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr90142123 : Nat.Prime 90142123 := 
  lucas 2 [2, 3, 7, 313, 6857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr313, pr6857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5769095873 : Nat.Prime 5769095873 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 90142123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr90142123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11538191747 : Nat.Prime 11538191747 := 
  lucas 2 [2, 5769095873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5769095873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item368260969916900171 : Extra.Classified 368260969916900171 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 1777, 5987, 11538191747] ⟨pr3, pr1777, pr5987, pr11538191747, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr14929 : Nat.Prime 14929 := 
  lucas 7 [2, 2, 2, 2, 3, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr663265613 : Nat.Prime 663265613 := 
  lucas 2 [2, 2, 29, 383, 14929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr383, pr14929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr978980044789 : Nat.Prime 978980044789 := 
  lucas 6 [2, 2, 3, 3, 41, 663265613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr663265613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item368334388991547983 : Extra.Classified 368334388991547983 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 59, 911, 978980044789] ⟨pr7, pr59, pr911, pr978980044789, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4289 : Nat.Prime 4289 := by norm_num
theorem pr514681 : Nat.Prime 514681 := 
  lucas 13 [2, 2, 2, 3, 5, 4289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr4289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr199889 : Nat.Prime 199889 := 
  lucas 6 [2, 2, 2, 2, 13, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71960041 : Nat.Prime 71960041 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 199889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr199889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431760247 : Nat.Prime 431760247 := 
  lucas 3 [2, 3, 71960041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71960041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36888320083910363 : Nat.Prime 36888320083910363 := 
  lucas 2 [2, 83, 514681, 431760247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr514681, pr431760247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73776640167820727 : Nat.Prime 73776640167820727 := 
  lucas 5 [2, 36888320083910363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr36888320083910363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item368883200839104659 : Extra.Classified 368883200839104659 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 73776640167820727] ⟨pr5, pr73776640167820727, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr10177 : Nat.Prime 10177 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7643 : Nat.Prime 7643 := by norm_num
theorem pr15287 : Nat.Prime 15287 := 
  lucas 5 [2, 7643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6634559 : Nat.Prime 6634559 := 
  lucas 7 [2, 7, 31, 15287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr15287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr291920597 : Nat.Prime 291920597 := 
  lucas 2 [2, 2, 11, 6634559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr6634559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item368985759602005471 : Extra.Classified 368985759602005471 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 11, 1613, 10177, 291920597] ⟨pr7, pr11, pr1613, pr10177, pr291920597, trivial⟩ (by decide +kernel)⟩
theorem pr6571 : Nat.Prime 6571 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr16433 : Nat.Prime 16433 := 
  lucas 3 [2, 2, 2, 2, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8513 : Nat.Prime 8513 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1293977 : Nat.Prime 1293977 := 
  lucas 3 [2, 2, 2, 19, 8513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr8513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr489123307 : Nat.Prime 489123307 := 
  lucas 2 [2, 3, 3, 3, 7, 1293977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr1293977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item369712998690922399 : Extra.Classified 369712998690922399 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 6571, 16433, 489123307] ⟨pr7, pr6571, pr16433, pr489123307, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr960587 : Nat.Prime 960587 := 
  lucas 2 [2, 11, 47, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr47, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1333294757 : Nat.Prime 1333294757 := 
  lucas 2 [2, 2, 347, 960587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr347, pr960587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6317 : Nat.Prime 6317 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2712020199550019 : Nat.Prime 2712020199550019 := 
  lucas 2 [2, 7, 23, 6317, 1333294757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr6317, pr1333294757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item371546767338352607 : Extra.Classified 371546767338352607 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [137, 2712020199550019] ⟨pr137, pr2712020199550019, trivial⟩ (by decide +kernel)⟩
theorem pr4813 : Nat.Prime 4813 := by norm_num
theorem pr481301 : Nat.Prime 481301 := 
  lucas 2 [2, 2, 5, 5, 4813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr4813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43317091 : Nat.Prime 43317091 := 
  lucas 2 [2, 3, 3, 5, 481301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr481301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr779707639 : Nat.Prime 779707639 := 
  lucas 6 [2, 3, 3, 43317091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43317091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr5072803 : Nat.Prime 5072803 := 
  lucas 3 [2, 3, 7, 269, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr269, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr371798505522758999 : Nat.Prime 371798505522758999 := 
  lucas 11 [2, 47, 5072803, 779707639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr5072803, pr779707639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item371798505522759127 : Extra.Classified 371798505522759127 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [371798505522758999] ⟨pr371798505522758999, trivial⟩ (by decide +kernel)⟩
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr15511 : Nat.Prime 15511 := 
  lucas 3 [2, 3, 5, 11, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr3181 : Nat.Prime 3181 := by norm_num
theorem pr19087 : Nat.Prime 19087 := 
  lucas 19 [2, 3, 3181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1336091 : Nat.Prime 1336091 := 
  lucas 2 [2, 5, 7, 19087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20217729013 : Nat.Prime 20217729013 := 
  lucas 2 [2, 2, 3, 13, 97, 1336091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr97, pr1336091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item372239870133403273 : Extra.Classified 372239870133403273 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1187, 15511, 20217729013] ⟨pr1187, pr15511, pr20217729013, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3607 : Nat.Prime 3607 := by norm_num
theorem pr64927 : Nat.Prime 64927 := 
  lucas 3 [2, 3, 3, 3607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85314079 : Nat.Prime 85314079 := 
  lucas 3 [2, 3, 3, 73, 64927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr73, pr64927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17404072117 : Nat.Prime 17404072117 := 
  lucas 2 [2, 2, 3, 17, 85314079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr85314079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372472657673523523 : Nat.Prime 372472657673523523 := 
  lucas 12 [2, 3, 37, 149, 647, 17404072117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr149, pr647, pr17404072117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item372472657673523779 : Extra.Classified 372472657673523779 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [372472657673523523] ⟨pr372472657673523523, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr6869 : Nat.Prime 6869 := by norm_num
theorem pr219809 : Nat.Prime 219809 := 
  lucas 3 [2, 2, 2, 2, 2, 6869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr6869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr286630937 : Nat.Prime 286630937 := 
  lucas 3 [2, 2, 2, 163, 219809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr163, pr219809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item372555204757501621 : Extra.Classified 372555204757501621 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 271, 353, 647, 286630937] ⟨pr3, pr7, pr271, pr353, pr647, pr286630937, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr16981 : Nat.Prime 16981 := 
  lucas 2 [2, 2, 3, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr203773 : Nat.Prime 203773 := 
  lucas 2 [2, 2, 3, 16981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr16981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr107033 : Nat.Prime 107033 := 
  lucas 3 [2, 2, 2, 17, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr2123748787 : Nat.Prime 2123748787 := 
  lucas 3 [2, 3, 3307, 107033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3307, pr107033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item372608651614657259 : Extra.Classified 372608651614657259 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 41, 203773, 2123748787] ⟨pr3, pr7, pr41, pr203773, pr2123748787, trivial⟩ (by decide +kernel)⟩
theorem pr5087 : Nat.Prime 5087 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr26203 : Nat.Prime 26203 := 
  lucas 3 [2, 3, 11, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr252213046051 : Nat.Prime 252213046051 := 
  lucas 7 [2, 3, 5, 5, 7, 89, 103, 26203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr89, pr103, pr26203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item373355259691078183 : Extra.Classified 373355259691078183 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 97, 5087, 252213046051] ⟨pr3, pr97, pr5087, pr252213046051, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr1980941 : Nat.Prime 1980941 := 
  lucas 3 [2, 2, 5, 13, 19, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr19, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr37748497571 : Nat.Prime 37748497571 := 
  lucas 2 [2, 5, 7, 19, 29, 31, 131, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr29, pr31, pr131, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item373887732633971557 : Extra.Classified 373887732633971557 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 1980941, 37748497571] ⟨pr5, pr1980941, pr37748497571, trivial⟩ (by decide +kernel)⟩
theorem pr2777 : Nat.Prime 2777 := by norm_num
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr3823 : Nat.Prime 3823 := by norm_num
theorem pr1631824613 : Nat.Prime 1631824613 := 
  lucas 2 [2, 2, 11, 89, 109, 3823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr89, pr109, pr3823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item373895882592386233 : Extra.Classified 373895882592386233 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 2777, 3929, 1631824613] ⟨pr3, pr7, pr2777, pr3929, pr1631824613, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr88321 : Nat.Prime 88321 := 
  lucas 34 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr106031 : Nat.Prime 106031 := 
  lucas 19 [2, 5, 23, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2120621 : Nat.Prime 2120621 := 
  lucas 2 [2, 2, 5, 106031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr106031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr207820859 : Nat.Prime 207820859 := 
  lucas 2 [2, 7, 7, 2120621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr2120621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item374092156214208623 : Extra.Classified 374092156214208623 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [89, 229, 88321, 207820859] ⟨pr89, pr229, pr88321, pr207820859, trivial⟩ (by decide +kernel)⟩
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr19963 : Nat.Prime 19963 := 
  lucas 2 [2, 3, 3, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr798521 : Nat.Prime 798521 := 
  lucas 3 [2, 2, 2, 5, 19963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr19963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr5978911 : Nat.Prime 5978911 := 
  lucas 12 [2, 3, 5, 7, 71, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr71, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr124131435756407 : Nat.Prime 124131435756407 := 
  lucas 5 [2, 13, 798521, 5978911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr798521, pr5978911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item374504541677079923 : Extra.Classified 374504541677079923 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 431, 124131435756407] ⟨pr7, pr431, pr124131435756407, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr21377 : Nat.Prime 21377 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6053 : Nat.Prime 6053 := by norm_num
theorem pr36319 : Nat.Prime 36319 := 
  lucas 6 [2, 3, 6053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr871657 : Nat.Prime 871657 := 
  lucas 5 [2, 2, 2, 3, 36319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr36319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3989 : Nat.Prime 3989 := by norm_num
theorem pr2675832452187157 : Nat.Prime 2675832452187157 := 
  lucas 2 [2, 2, 3, 3, 3989, 21377, 871657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3989, pr21377, pr871657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74923308661240397 : Nat.Prime 74923308661240397 := 
  lucas 2 [2, 2, 7, 2675832452187157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2675832452187157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item374616543306202049 : Extra.Classified 374616543306202049 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 74923308661240397] ⟨pr5, pr74923308661240397, trivial⟩ (by decide +kernel)⟩
theorem pr8629 : Nat.Prime 8629 := by norm_num
theorem pr103549 : Nat.Prime 103549 := 
  lucas 2 [2, 2, 3, 8629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2278079 : Nat.Prime 2278079 := 
  lucas 11 [2, 11, 103549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr103549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4556159 : Nat.Prime 4556159 := 
  lucas 11 [2, 2278079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2278079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr53607860432179769 : Nat.Prime 53607860432179769 := 
  lucas 3 [2, 2, 2, 11, 13, 17, 223, 2713, 4556159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr17, pr223, pr2713, pr4556159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item375255023025258391 : Extra.Classified 375255023025258391 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 53607860432179769] ⟨pr7, pr53607860432179769, trivial⟩ (by decide +kernel)⟩
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr36251 : Nat.Prime 36251 := 
  lucas 2 [2, 5, 5, 5, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr365482583 : Nat.Prime 365482583 := 
  lucas 5 [2, 71, 71, 36251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr71, pr36251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item375383772610273039 : Extra.Classified 375383772610273039 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 31, 1447, 3271, 365482583] ⟨pr7, pr31, pr1447, pr3271, pr365482583, trivial⟩ (by decide +kernel)⟩
theorem pr6581 : Nat.Prime 6581 := by norm_num
theorem pr13163 : Nat.Prime 13163 := 
  lucas 2 [2, 6581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64682983 : Nat.Prime 64682983 := 
  lucas 5 [2, 3, 3, 3, 7, 13, 13163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr13, pr13163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4423 : Nat.Prime 4423 := by norm_num
theorem pr830312099 : Nat.Prime 830312099 := 
  lucas 2 [2, 7, 11, 23, 53, 4423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr23, pr53, pr4423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item375949443690179221 : Extra.Classified 375949443690179221 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 64682983, 830312099] ⟨pr7, pr64682983, pr830312099, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr27427 : Nat.Prime 27427 := 
  lucas 5 [2, 3, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36473 : Nat.Prime 36473 := 
  lucas 3 [2, 2, 2, 47, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62489549648429 : Nat.Prime 62489549648429 := 
  lucas 11 [2, 2, 7, 23, 97, 27427, 36473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr97, pr27427, pr36473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr124979099296859 : Nat.Prime 124979099296859 := 
  lucas 2 [2, 62489549648429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr62489549648429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item377061942578639987 : Extra.Classified 377061942578639987 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 431, 124979099296859] ⟨pr7, pr431, pr124979099296859, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr6199 : Nat.Prime 6199 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr42071 : Nat.Prime 42071 := 
  lucas 7 [2, 5, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item377763343391403517 : Extra.Classified 377763343391403517 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 23, 61, 211, 233, 6199, 42071] ⟨pr3, pr7, pr23, pr61, pr211, pr233, pr6199, pr42071, trivial⟩ (by decide +kernel)⟩
theorem pr5279 : Nat.Prime 5279 := by norm_num
theorem pr73907 : Nat.Prime 73907 := 
  lucas 2 [2, 7, 5279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr5279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr13322325329 : Nat.Prime 13322325329 := 
  lucas 3 [2, 2, 2, 2, 13, 23, 571, 4877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr23, pr571, pr4877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item379076042764821539 : Extra.Classified 379076042764821539 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 11, 73907, 13322325329] ⟨pr5, pr7, pr11, pr73907, pr13322325329, trivial⟩ (by decide +kernel)⟩
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr114967 : Nat.Prime 114967 := 
  lucas 3 [2, 3, 3, 3, 2129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr689803 : Nat.Prime 689803 := 
  lucas 5 [2, 3, 114967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr114967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr37361 : Nat.Prime 37361 := 
  lucas 3 [2, 2, 2, 2, 5, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr550101794839 : Nat.Prime 550101794839 := 
  lucas 3 [2, 3, 487, 5039, 37361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr487, pr5039, pr37361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item379461868385326973 : Extra.Classified 379461868385326973 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [689803, 550101794839] ⟨pr689803, pr550101794839, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [368260969916900171, 368334388991547983, 368883200839104659, 368985759602005471, 369712998690922399, 371546767338352607, 371798505522759127, 372239870133403273, 372472657673523779, 372555204757501621, 372608651614657259, 373355259691078183, 373887732633971557, 373895882592386233, 374092156214208623, 374504541677079923, 374616543306202049, 375255023025258391, 375383772610273039, 375949443690179221, 377061942578639987, 377763343391403517, 379076042764821539, 379461868385326973]
theorem checked : Safe Extra.Classified entries :=
  cons item368260969916900171 (
  cons item368334388991547983 (
  cons item368883200839104659 (
  cons item368985759602005471 (
  cons item369712998690922399 (
  cons item371546767338352607 (
  cons item371798505522759127 (
  cons item372239870133403273 (
  cons item372472657673523779 (
  cons item372555204757501621 (
  cons item372608651614657259 (
  cons item373355259691078183 (
  cons item373887732633971557 (
  cons item373895882592386233 (
  cons item374092156214208623 (
  cons item374504541677079923 (
  cons item374616543306202049 (
  cons item375255023025258391 (
  cons item375383772610273039 (
  cons item375949443690179221 (
  cons item377061942578639987 (
  cons item377763343391403517 (
  cons item379076042764821539 (
  cons item379461868385326973 (nil))))))))))))))))))))))))
end Sieve.Check15b11
