import Extra
namespace Sieve.Check15b50
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr9967 : Nat.Prime 9967 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr9173 : Nat.Prime 9173 := by norm_num
theorem pr2525418631 : Nat.Prime 2525418631 := 
  lucas 7 [2, 3, 3, 5, 7, 19, 23, 9173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr19, pr23, pr9173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item960444027873485173 : Extra.Classified 960444027873485173 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [3, 7, 23, 79, 9967, 2525418631] ⟨pr3, pr7, pr23, pr79, pr9967, pr2525418631, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr23687 : Nat.Prime 23687 := 
  lucas 5 [2, 13, 911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142123 : Nat.Prime 142123 := 
  lucas 2 [2, 3, 23687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr69431 : Nat.Prime 69431 := 
  lucas 13 [2, 5, 53, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138863 : Nat.Prime 138863 := 
  lucas 5 [2, 69431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr69431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr192160305308743579 : Nat.Prime 192160305308743579 := 
  lucas 3 [2, 3, 3, 419, 1291, 138863, 142123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr419, pr1291, pr138863, pr142123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item960801526543718407 : Extra.Classified 960801526543718407 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 192160305308743579] ⟨pr5, pr192160305308743579, trivial⟩ (by decide +kernel)⟩
theorem pr9601 : Nat.Prime 9601 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr17573 : Nat.Prime 17573 := 
  lucas 2 [2, 2, 23, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1405841 : Nat.Prime 1405841 := 
  lucas 3 [2, 2, 2, 2, 5, 17573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr17573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11404182193 : Nat.Prime 11404182193 := 
  lucas 5 [2, 2, 2, 2, 3, 13, 13, 1405841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr13, pr1405841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100083102925769 : Nat.Prime 100083102925769 := 
  lucas 3 [2, 2, 2, 1097, 11404182193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1097, pr11404182193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item960897871190308171 : Extra.Classified 960897871190308171 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [9601, 100083102925769] ⟨pr9601, pr100083102925769, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr68340361 : Nat.Prime 68340361 := 
  lucas 13 [2, 2, 2, 3, 5, 11, 23, 2251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr23, pr2251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr420177178217023 : Nat.Prime 420177178217023 := 
  lucas 5 [2, 3, 491, 2087, 68340361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr491, pr2087, pr68340361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4201771782170231 : Nat.Prime 4201771782170231 := 
  lucas 11 [2, 5, 420177178217023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr420177178217023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item962205738116982907 : Extra.Classified 962205738116982907 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [229, 4201771782170231] ⟨pr229, pr4201771782170231, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr176047 : Nat.Prime 176047 := 
  lucas 3 [2, 3, 13, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr704189 : Nat.Prime 704189 := 
  lucas 2 [2, 2, 176047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr176047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5633513 : Nat.Prime 5633513 := 
  lucas 3 [2, 2, 2, 704189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr704189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr31391 : Nat.Prime 31391 := 
  lucas 31 [2, 5, 43, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8145587809 : Nat.Prime 8145587809 := 
  lucas 22 [2, 2, 2, 2, 2, 3, 3, 17, 53, 31391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr17, pr53, pr31391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item963653771107503389 : Extra.Classified 963653771107503389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 5633513, 8145587809] ⟨pr3, pr7, pr5633513, pr8145587809, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr10159 : Nat.Prime 10159 := 
  lucas 3 [2, 3, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85254329 : Nat.Prime 85254329 := 
  lucas 3 [2, 2, 2, 1049, 10159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1049, pr10159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr196508841223789 : Nat.Prime 196508841223789 := 
  lucas 2 [2, 2, 3, 3, 43, 1489, 85254329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr43, pr1489, pr85254329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2358106094685469 : Nat.Prime 2358106094685469 := 
  lucas 2 [2, 2, 3, 196508841223789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr196508841223789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item964465392726356837 : Extra.Classified 964465392726356837 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [409, 2358106094685469] ⟨pr409, pr2358106094685469, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr30341 : Nat.Prime 30341 := 
  lucas 2 [2, 2, 5, 37, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287511317 : Nat.Prime 287511317 := 
  lucas 2 [2, 2, 23, 103, 30341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr103, pr30341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item964921916250302159 : Extra.Classified 964921916250302159 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 97, 1811, 3821, 287511317] ⟨pr5, pr97, pr1811, pr3821, pr287511317, trivial⟩ (by decide +kernel)⟩
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr170509 : Nat.Prime 170509 := 
  lucas 7 [2, 2, 3, 13, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1226501 : Nat.Prime 1226501 := 
  lucas 2 [2, 2, 5, 5, 5, 11, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr11, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3433 : Nat.Prime 3433 := by norm_num
theorem pr20599 : Nat.Prime 20599 := 
  lucas 3 [2, 3, 3433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr808470211169 : Nat.Prime 808470211169 := 
  lucas 3 [2, 2, 2, 2, 2, 20599, 1226501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr20599, pr1226501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item964960130653505149 : Extra.Classified 964960130653505149 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 170509, 808470211169] ⟨pr7, pr170509, pr808470211169, trivial⟩ (by decide +kernel)⟩
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr64871 : Nat.Prime 64871 := 
  lucas 7 [2, 5, 13, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53713189 : Nat.Prime 53713189 := 
  lucas 7 [2, 2, 3, 3, 23, 64871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr64871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr537131891 : Nat.Prime 537131891 := 
  lucas 2 [2, 5, 53713189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53713189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25876865980817 : Nat.Prime 25876865980817 := 
  lucas 3 [2, 2, 2, 2, 3011, 537131891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3011, pr537131891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item965647007806150037 : Extra.Classified 965647007806150037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 1777, 25876865980817] ⟨pr3, pr7, pr1777, pr25876865980817, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr669247 : Nat.Prime 669247 := 
  lucas 6 [2, 3, 71, 1571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr1571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr765799264691 : Nat.Prime 765799264691 := 
  lucas 6 [2, 5, 17, 53, 127, 669247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr53, pr127, pr669247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1030765810274087 : Nat.Prime 1030765810274087 := 
  lucas 5 [2, 673, 765799264691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr673, pr765799264691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item965827564226819527 : Extra.Classified 965827564226819527 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [937, 1030765810274087] ⟨pr937, pr1030765810274087, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1873 : Nat.Prime 1873 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr8552119 : Nat.Prime 8552119 := 
  lucas 6 [2, 3, 761, 1873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr761, pr1873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr18919297 : Nat.Prime 18919297 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 1493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr1493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item968049874693272233 : Extra.Classified 968049874693272233 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [31, 193, 8552119, 18919297] ⟨pr31, pr193, pr8552119, pr18919297, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr37049 : Nat.Prime 37049 := 
  lucas 6 [2, 2, 2, 11, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr82279 : Nat.Prime 82279 := 
  lucas 6 [2, 3, 3, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5099 : Nat.Prime 5099 := by norm_num
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr8710502373203 : Nat.Prime 8710502373203 := 
  lucas 2 [2, 7, 1483, 5099, 82279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1483, pr5099, pr82279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item968146207274397937 : Extra.Classified 968146207274397937 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 37049, 8710502373203] ⟨pr3, pr37049, pr8710502373203, trivial⟩ (by decide +kernel)⟩
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr517737271 : Nat.Prime 517737271 := 
  lucas 7 [2, 3, 5, 19, 881, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr881, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5303 : Nat.Prime 5303 := by norm_num
theorem pr10607 : Nat.Prime 10607 := 
  lucas 5 [2, 5303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131799341603929 : Nat.Prime 131799341603929 := 
  lucas 11 [2, 2, 2, 3, 10607, 517737271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr10607, pr517737271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr968725160788878151 : Nat.Prime 968725160788878151 := 
  lucas 7 [2, 3, 5, 5, 7, 7, 131799341603929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr7, pr131799341603929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item968725160788878407 : Extra.Classified 968725160788878407 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [968725160788878151] ⟨pr968725160788878151, trivial⟩ (by decide +kernel)⟩
theorem pr6329 : Nat.Prime 6329 := by norm_num
theorem pr151897 : Nat.Prime 151897 := 
  lucas 10 [2, 2, 2, 3, 6329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr6329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123947953 : Nat.Prime 123947953 := 
  lucas 10 [2, 2, 2, 2, 3, 17, 151897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr151897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr260613127 : Nat.Prime 260613127 := 
  lucas 5 [2, 3, 3, 3, 3, 3, 3, 37, 4831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr37, pr4831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr323024636165790311 : Nat.Prime 323024636165790311 := 
  lucas 7 [2, 5, 123947953, 260613127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr123947953, pr260613127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item969073908497372981 : Extra.Classified 969073908497372981 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 323024636165790311] ⟨pr3, pr323024636165790311, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr503551 : Nat.Prime 503551 := 
  lucas 6 [2, 3, 3, 3, 5, 5, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr25447 : Nat.Prime 25447 := 
  lucas 3 [2, 3, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1170563 : Nat.Prime 1170563 := 
  lucas 2 [2, 23, 25447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr25447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2341127 : Nat.Prime 2341127 := 
  lucas 5 [2, 1170563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1170563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item970808615998587479 : Extra.Classified 970808615998587479 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 313, 877, 503551, 2341127] ⟨pr3, pr313, pr877, pr503551, pr2341127, trivial⟩ (by decide +kernel)⟩
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr406267 : Nat.Prime 406267 := 
  lucas 3 [2, 3, 7, 17, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15973 : Nat.Prime 15973 := 
  lucas 7 [2, 2, 3, 11, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr201419531 : Nat.Prime 201419531 := 
  lucas 2 [2, 5, 13, 97, 15973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr97, pr15973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item972059860068630239 : Extra.Classified 972059860068630239 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 1697, 406267, 201419531] ⟨pr7, pr1697, pr406267, pr201419531, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr2462329 : Nat.Prime 2462329 := 
  lucas 31 [2, 2, 2, 3, 3, 11, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9849317 : Nat.Prime 9849317 := 
  lucas 2 [2, 2, 2462329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2462329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr8821 : Nat.Prime 8821 := by norm_num
theorem pr86886851 : Nat.Prime 86886851 := 
  lucas 2 [2, 5, 5, 197, 8821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr197, pr8821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item973017469623184127 : Extra.Classified 973017469623184127 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 379, 9849317, 86886851] ⟨pr3, pr379, pr9849317, pr86886851, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr545917 : Nat.Prime 545917 := 
  lucas 2 [2, 2, 3, 7, 67, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr67, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr159283463066437 : Nat.Prime 159283463066437 := 
  lucas 2 [2, 2, 3, 107, 223, 1019, 545917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr107, pr223, pr1019, pr545917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item973062675872867729 : Extra.Classified 973062675872867729 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [41, 149, 159283463066437] ⟨pr41, pr149, pr159283463066437, trivial⟩ (by decide +kernel)⟩
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr84521 : Nat.Prime 84521 := 
  lucas 3 [2, 2, 2, 5, 2113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr2113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr19007609 : Nat.Prime 19007609 := 
  lucas 3 [2, 2, 2, 379, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr379, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item973235183760475267 : Extra.Classified 973235183760475267 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 17, 7127, 84521, 19007609] ⟨pr5, pr17, pr7127, pr84521, pr19007609, trivial⟩ (by decide +kernel)⟩
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr4099 : Nat.Prime 4099 := by norm_num
theorem pr754217 : Nat.Prime 754217 := 
  lucas 3 [2, 2, 2, 23, 4099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr4099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5629207 : Nat.Prime 5629207 := 
  lucas 5 [2, 3, 11, 19, 67, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr67, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item973997347571593717 : Extra.Classified 973997347571593717 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 13, 2521, 754217, 5629207] ⟨pr7, pr13, pr2521, pr754217, pr5629207, trivial⟩ (by decide +kernel)⟩
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr297067 : Nat.Prime 297067 := 
  lucas 2 [2, 3, 7, 11, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10903 : Nat.Prime 10903 := 
  lucas 3 [2, 3, 23, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr2072355017 : Nat.Prime 2072355017 := 
  lucas 3 [2, 2, 2, 23, 1033, 10903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr1033, pr10903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item974539579643025041 : Extra.Classified 974539579643025041 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1583, 297067, 2072355017] ⟨pr1583, pr297067, pr2072355017, trivial⟩ (by decide +kernel)⟩
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr25243 : Nat.Prime 25243 := 
  lucas 2 [2, 3, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14943857 : Nat.Prime 14943857 := 
  lucas 3 [2, 2, 2, 2, 37, 25243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr25243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1882925983 : Nat.Prime 1882925983 := 
  lucas 3 [2, 3, 3, 7, 14943857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr14943857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item975875755360246567 : Extra.Classified 975875755360246567 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 131, 193, 6833, 1882925983] ⟨pr3, pr131, pr193, pr6833, pr1882925983, trivial⟩ (by decide +kernel)⟩
theorem pr285661 : Nat.Prime 285661 := 
  lucas 10 [2, 2, 3, 3, 3, 5, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr3931 : Nat.Prime 3931 := by norm_num
theorem pr488210694379 : Nat.Prime 488210694379 := 
  lucas 3 [2, 3, 11, 769, 2447, 3931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr769, pr2447, pr3931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item976239286168997657 : Extra.Classified 976239286168997657 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 285661, 488210694379] ⟨pr7, pr285661, pr488210694379, trivial⟩ (by decide +kernel)⟩
theorem pr5653 : Nat.Prime 5653 := by norm_num
theorem pr5743 : Nat.Prime 5743 := by norm_num
theorem pr16907393 : Nat.Prime 16907393 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 23, 5743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr23, pr5743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101444359 : Nat.Prime 101444359 := 
  lucas 3 [2, 3, 16907393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr16907393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr172765018483669 : Nat.Prime 172765018483669 := 
  lucas 6 [2, 2, 3, 3, 3, 13, 1213, 101444359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr1213, pr101444359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item976640649488197241 : Extra.Classified 976640649488197241 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5653, 172765018483669] ⟨pr5653, pr172765018483669, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [960444027873485173, 960801526543718407, 960897871190308171, 962205738116982907, 963653771107503389, 964465392726356837, 964921916250302159, 964960130653505149, 965647007806150037, 965827564226819527, 968049874693272233, 968146207274397937, 968725160788878407, 969073908497372981, 970808615998587479, 972059860068630239, 973017469623184127, 973062675872867729, 973235183760475267, 973997347571593717, 974539579643025041, 975875755360246567, 976239286168997657, 976640649488197241]
theorem checked : Safe Extra.Classified entries :=
  cons item960444027873485173 (
  cons item960801526543718407 (
  cons item960897871190308171 (
  cons item962205738116982907 (
  cons item963653771107503389 (
  cons item964465392726356837 (
  cons item964921916250302159 (
  cons item964960130653505149 (
  cons item965647007806150037 (
  cons item965827564226819527 (
  cons item968049874693272233 (
  cons item968146207274397937 (
  cons item968725160788878407 (
  cons item969073908497372981 (
  cons item970808615998587479 (
  cons item972059860068630239 (
  cons item973017469623184127 (
  cons item973062675872867729 (
  cons item973235183760475267 (
  cons item973997347571593717 (
  cons item974539579643025041 (
  cons item975875755360246567 (
  cons item976239286168997657 (
  cons item976640649488197241 (nil))))))))))))))))))))))))
end Sieve.Check15b50
