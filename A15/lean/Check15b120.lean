import Extra
namespace Sieve.Check15b120
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr284161 : Nat.Prime 284161 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr118779299 : Nat.Prime 118779299 := 
  lucas 2 [2, 11, 19, 284161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr284161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr4988730559 : Nat.Prime 4988730559 := 
  lucas 3 [2, 3, 7, 118779299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr118779299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr54983 : Nat.Prime 54983 := 
  lucas 5 [2, 37, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2194362978603977 : Nat.Prime 2194362978603977 := 
  lucas 3 [2, 2, 2, 54983, 4988730559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr54983, pr4988730559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1972732317764975579 : Extra.Classified 1972732317764975579 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [29, 31, 2194362978603977] ⟨pr29, pr31, pr2194362978603977, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr14221 : Nat.Prime 14221 := 
  lucas 2 [2, 2, 3, 3, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr426631 : Nat.Prime 426631 := 
  lucas 3 [2, 3, 5, 14221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr14221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6826097 : Nat.Prime 6826097 := 
  lucas 3 [2, 2, 2, 2, 426631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr426631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr74933 : Nat.Prime 74933 := 
  lucas 2 [2, 2, 11, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101276985447199 : Nat.Prime 101276985447199 := 
  lucas 3 [2, 3, 3, 11, 74933, 6826097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr74933, pr6826097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1972774399525989329 : Extra.Classified 1972774399525989329 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 43, 151, 101276985447199] ⟨pr3, pr43, pr151, pr101276985447199, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr148207 : Nat.Prime 148207 := 
  lucas 3 [2, 3, 17, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr25693 : Nat.Prime 25693 := 
  lucas 2 [2, 2, 3, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10431359 : Nat.Prime 10431359 := 
  lucas 7 [2, 7, 29, 25693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr25693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1974786732719707177 : Nat.Prime 1974786732719707177 := 
  lucas 5 [2, 2, 2, 3, 3, 113, 157, 148207, 10431359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr113, pr157, pr148207, pr10431359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1974786732719707241 : Extra.Classified 1974786732719707241 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1974786732719707177] ⟨pr1974786732719707177, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr11593 : Nat.Prime 11593 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr25361659429 : Nat.Prime 25361659429 := 
  lucas 6 [2, 2, 3, 7, 53, 1249, 4561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr53, pr1249, pr4561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304339913149 : Nat.Prime 304339913149 := 
  lucas 6 [2, 2, 3, 25361659429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr25361659429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56451401810181713 : Nat.Prime 56451401810181713 := 
  lucas 3 [2, 2, 2, 2, 11593, 304339913149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11593, pr304339913149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1975799063356376339 : Extra.Classified 1975799063356376339 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 56451401810181713] ⟨pr5, pr7, pr56451401810181713, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr7841 : Nat.Prime 7841 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr66962141 : Nat.Prime 66962141 := 
  lucas 2 [2, 2, 5, 7, 61, 7841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr61, pr7841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1205318539 : Nat.Prime 1205318539 := 
  lucas 2 [2, 3, 3, 66962141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr66962141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1975948912483330453 : Nat.Prime 1975948912483330453 := 
  lucas 5 [2, 2, 3, 41, 41, 181, 449, 1205318539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr41, pr181, pr449, pr1205318539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1975948912483346837 : Extra.Classified 1975948912483346837 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1975948912483330453] ⟨pr1975948912483330453, trivial⟩ (by decide +kernel)⟩
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr374789 : Nat.Prime 374789 := 
  lucas 2 [2, 2, 43, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18739451 : Nat.Prime 18739451 := 
  lucas 2 [2, 5, 5, 374789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr374789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224873413 : Nat.Prime 224873413 := 
  lucas 2 [2, 2, 3, 18739451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr18739451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr974383 : Nat.Prime 974383 := 
  lucas 5 [2, 3, 251, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr251, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr2928995299 : Nat.Prime 2928995299 := 
  lucas 2 [2, 3, 3, 167, 974383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr167, pr974383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1975959508641260557 : Extra.Classified 1975959508641260557 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 224873413, 2928995299] ⟨pr3, pr224873413, pr2928995299, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr8663 : Nat.Prime 8663 := by norm_num
theorem pr17327 : Nat.Prime 17327 := 
  lucas 5 [2, 8663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39301 : Nat.Prime 39301 := 
  lucas 7 [2, 2, 3, 5, 5, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1976398467571537123 : Extra.Classified 1976398467571537123 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 83, 1481, 3373, 17327, 39301] ⟨pr7, pr83, pr1481, pr3373, pr17327, pr39301, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr25540133 : Nat.Prime 25540133 := 
  lucas 2 [2, 2, 67, 157, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr157, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5431 : Nat.Prime 5431 := by norm_num
theorem pr277416924647 : Nat.Prime 277416924647 := 
  lucas 5 [2, 5431, 25540133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5431, pr25540133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1978505048802220303 : Extra.Classified 1978505048802220303 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 29, 79, 283, 277416924647] ⟨pr11, pr29, pr79, pr283, pr277416924647, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr4583 : Nat.Prime 4583 := by norm_num
theorem pr201653 : Nat.Prime 201653 := 
  lucas 2 [2, 2, 11, 4583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr4583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8469427 : Nat.Prime 8469427 := 
  lucas 5 [2, 3, 7, 201653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr201653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33877709 : Nat.Prime 33877709 := 
  lucas 2 [2, 2, 8469427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8469427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3658792573 : Nat.Prime 3658792573 := 
  lucas 2 [2, 2, 3, 3, 3, 33877709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr33877709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3150791176994389 : Nat.Prime 3150791176994389 := 
  lucas 7 [2, 2, 3, 3, 19, 1259, 3658792573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr1259, pr3658792573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1978696859152476293 : Nat.Prime 1978696859152476293 := 
  lucas 2 [2, 2, 157, 3150791176994389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr157, pr3150791176994389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1978696859152478341 : Extra.Classified 1978696859152478341 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1978696859152476293] ⟨pr1978696859152476293, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr9781 : Nat.Prime 9781 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr774541 : Nat.Prime 774541 := 
  lucas 6 [2, 2, 3, 3, 5, 13, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334601713 : Nat.Prime 334601713 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 774541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr774541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4015220557 : Nat.Prime 4015220557 := 
  lucas 2 [2, 2, 3, 334601713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr334601713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1979077852202180683 : Extra.Classified 1979077852202180683 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 23, 313, 9781, 4015220557] ⟨pr7, pr23, pr313, pr9781, pr4015220557, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr5644549199 : Nat.Prime 5644549199 := 
  lucas 7 [2, 43, 197, 211, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr197, pr211, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11289098399 : Nat.Prime 11289098399 := 
  lucas 13 [2, 5644549199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5644549199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5222540123148583 : Nat.Prime 5222540123148583 := 
  lucas 5 [2, 3, 3, 3, 13, 659, 11289098399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr659, pr11289098399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1979342706673329341 : Extra.Classified 1979342706673329341 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [379, 5222540123148583] ⟨pr379, pr5222540123148583, trivial⟩ (by decide +kernel)⟩
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4723 : Nat.Prime 4723 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr94195513 : Nat.Prime 94195513 := 
  lucas 7 [2, 2, 2, 3, 3, 277, 4723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr277, pr4723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18855151631504941 : Nat.Prime 18855151631504941 := 
  lucas 6 [2, 2, 3, 5, 23, 73, 1987, 94195513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr73, pr1987, pr94195513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1979790921308018821 : Extra.Classified 1979790921308018821 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 7, 18855151631504941] ⟨pr3, pr5, pr7, pr18855151631504941, trivial⟩ (by decide +kernel)⟩
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1257013 : Nat.Prime 1257013 := 
  lucas 2 [2, 2, 3, 3, 3, 103, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr103, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20011 : Nat.Prime 20011 := 
  lucas 12 [2, 3, 5, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4442443 : Nat.Prime 4442443 := 
  lucas 2 [2, 3, 37, 20011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr20011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1982388469770842249 : Extra.Classified 1982388469770842249 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 73, 1621, 1257013, 4442443] ⟨pr3, pr73, pr1621, pr1257013, pr4442443, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1651843 : Nat.Prime 1651843 := 
  lucas 2 [2, 3, 3, 163, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr163, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16518431 : Nat.Prime 16518431 := 
  lucas 13 [2, 5, 1651843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1651843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33036863 : Nat.Prime 33036863 := 
  lucas 5 [2, 16518431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16518431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr205913 : Nat.Prime 205913 := 
  lucas 3 [2, 2, 2, 7, 3677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr3677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1134580631 : Nat.Prime 1134580631 := 
  lucas 7 [2, 5, 19, 29, 205913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr29, pr205913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1986598198046429437 : Extra.Classified 1986598198046429437 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [53, 33036863, 1134580631] ⟨pr53, pr33036863, pr1134580631, trivial⟩ (by decide +kernel)⟩
theorem pr4337 : Nat.Prime 4337 := by norm_num
theorem pr5531 : Nat.Prime 5531 := by norm_num
theorem pr143927683 : Nat.Prime 143927683 := 
  lucas 2 [2, 3, 4337, 5531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4337, pr5531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr21401 : Nat.Prime 21401 := 
  lucas 3 [2, 2, 2, 5, 5, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1986714321019159469 : Nat.Prime 1986714321019159469 := 
  lucas 2 [2, 2, 11, 107, 137, 21401, 143927683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr107, pr137, pr21401, pr143927683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1986714321019159477 : Extra.Classified 1986714321019159477 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [1986714321019159469] ⟨pr1986714321019159469, trivial⟩ (by decide +kernel)⟩
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr87877 : Nat.Prime 87877 := 
  lucas 2 [2, 2, 3, 3, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3847 : Nat.Prime 3847 := by norm_num
theorem pr407783 : Nat.Prime 407783 := 
  lucas 5 [2, 53, 3847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr3847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr128646740620691 : Nat.Prime 128646740620691 := 
  lucas 2 [2, 5, 359, 87877, 407783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr359, pr87877, pr407783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397518428517935191 : Nat.Prime 397518428517935191 := 
  lucas 12 [2, 3, 5, 103, 128646740620691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr103, pr128646740620691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1987592142589678003 : Extra.Classified 1987592142589678003 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 397518428517935191] ⟨pr5, pr397518428517935191, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr56179 : Nat.Prime 56179 := 
  lucas 3 [2, 3, 3, 3121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8669 : Nat.Prime 8669 := by norm_num
theorem pr5496459765787 : Nat.Prime 5496459765787 := 
  lucas 3 [2, 3, 3, 3, 11, 19, 8669, 56179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr19, pr8669, pr56179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2671279446172483 : Nat.Prime 2671279446172483 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 5496459765787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr5496459765787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1990103187398499839 : Extra.Classified 1990103187398499839 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 149, 2671279446172483] ⟨pr5, pr149, pr2671279446172483, trivial⟩ (by decide +kernel)⟩
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr63696133 : Nat.Prime 63696133 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 19, 3449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr19, pr3449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3821767981 : Nat.Prime 3821767981 := 
  lucas 2 [2, 2, 3, 5, 63696133] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr63696133, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr17305355238302063 : Nat.Prime 17305355238302063 := 
  lucas 7 [2, 23, 173, 569, 3821767981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr173, pr569, pr3821767981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1990115852404737373 : Extra.Classified 1990115852404737373 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 23, 17305355238302063] ⟨pr5, pr23, pr17305355238302063, trivial⟩ (by decide +kernel)⟩
theorem pr8233 : Nat.Prime 8233 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr11941 : Nat.Prime 11941 := 
  lucas 10 [2, 2, 3, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4951 : Nat.Prime 4951 := by norm_num
theorem pr188710692073 : Nat.Prime 188710692073 := 
  lucas 5 [2, 2, 2, 3, 7, 19, 4951, 11941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr19, pr4951, pr11941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1990232218759209041 : Extra.Classified 1990232218759209041 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 61, 8233, 188710692073] ⟨pr3, pr7, pr61, pr8233, pr188710692073, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr25703 : Nat.Prime 25703 := 
  lucas 5 [2, 71, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr9068532461 : Nat.Prime 9068532461 := 
  lucas 3 [2, 2, 5, 13, 23, 59, 25703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr23, pr59, pr25703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1991198938170407429 : Extra.Classified 1991198938170407429 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 89, 601, 821, 9068532461] ⟨pr5, pr89, pr601, pr821, pr9068532461, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr38567 : Nat.Prime 38567 := 
  lucas 5 [2, 11, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9487483 : Nat.Prime 9487483 := 
  lucas 2 [2, 3, 41, 38567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr38567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3299 : Nat.Prime 3299 := by norm_num
theorem pr1088671 : Nat.Prime 1088671 := 
  lucas 11 [2, 3, 5, 11, 3299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr3299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227232447312047 : Nat.Prime 227232447312047 := 
  lucas 5 [2, 11, 1088671, 9487483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1088671, pr9487483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1991237935795469909 : Extra.Classified 1991237935795469909 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 23, 127, 227232447312047] ⟨pr3, pr23, pr127, pr227232447312047, trivial⟩ (by decide +kernel)⟩
theorem pr7369 : Nat.Prime 7369 := by norm_num
theorem pr307339 : Nat.Prime 307339 := 
  lucas 2 [2, 3, 181, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr181, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141481 : Nat.Prime 141481 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 5, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125635129 : Nat.Prime 125635129 := 
  lucas 17 [2, 2, 2, 3, 37, 141481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr37, pr141481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1991752451671836557 : Extra.Classified 1991752451671836557 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 7369, 307339, 125635129] ⟨pr7, pr7369, pr307339, pr125635129, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr32609 : Nat.Prime 32609 := 
  lucas 3 [2, 2, 2, 2, 2, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1991805032693309789 : Extra.Classified 1991805032693309789 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 37, 59, 523, 577, 997, 32609] ⟨pr3, pr31, pr37, pr59, pr523, pr577, pr997, pr32609, trivial⟩ (by decide +kernel)⟩
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr46327 : Nat.Prime 46327 := 
  lucas 3 [2, 3, 7, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr30517 : Nat.Prime 30517 := 
  lucas 2 [2, 2, 3, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2136191 : Nat.Prime 2136191 := 
  lucas 14 [2, 5, 7, 30517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr30517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14332863234523 : Nat.Prime 14332863234523 := 
  lucas 2 [2, 3, 7, 107, 1493, 2136191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr107, pr1493, pr2136191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1991995665197241071 : Extra.Classified 1991995665197241071 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 46327, 14332863234523] ⟨pr3, pr46327, pr14332863234523, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1972732317764975579, 1972774399525989329, 1974786732719707241, 1975799063356376339, 1975948912483346837, 1975959508641260557, 1976398467571537123, 1978505048802220303, 1978696859152478341, 1979077852202180683, 1979342706673329341, 1979790921308018821, 1982388469770842249, 1986598198046429437, 1986714321019159477, 1987592142589678003, 1990103187398499839, 1990115852404737373, 1990232218759209041, 1991198938170407429, 1991237935795469909, 1991752451671836557, 1991805032693309789, 1991995665197241071]
theorem checked : Safe Extra.Classified entries :=
  cons item1972732317764975579 (
  cons item1972774399525989329 (
  cons item1974786732719707241 (
  cons item1975799063356376339 (
  cons item1975948912483346837 (
  cons item1975959508641260557 (
  cons item1976398467571537123 (
  cons item1978505048802220303 (
  cons item1978696859152478341 (
  cons item1979077852202180683 (
  cons item1979342706673329341 (
  cons item1979790921308018821 (
  cons item1982388469770842249 (
  cons item1986598198046429437 (
  cons item1986714321019159477 (
  cons item1987592142589678003 (
  cons item1990103187398499839 (
  cons item1990115852404737373 (
  cons item1990232218759209041 (
  cons item1991198938170407429 (
  cons item1991237935795469909 (
  cons item1991752451671836557 (
  cons item1991805032693309789 (
  cons item1991995665197241071 (nil))))))))))))))))))))))))
end Sieve.Check15b120
