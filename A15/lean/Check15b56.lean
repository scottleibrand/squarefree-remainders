import Extra
namespace Sieve.Check15b56
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7591 : Nat.Prime 7591 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr46853 : Nat.Prime 46853 := 
  lucas 2 [2, 2, 13, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr981400921 : Nat.Prime 981400921 := 
  lucas 11 [2, 2, 2, 3, 5, 19, 239, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr19, pr239, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1047138461028283873 : Extra.Classified 1047138461028283873 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7591, 46853, 981400921] ⟨pr3, pr7591, pr46853, pr981400921, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr478627 : Nat.Prime 478627 := 
  lucas 3 [2, 3, 241, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr241, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr79151 : Nat.Prime 79151 := 
  lucas 13 [2, 5, 5, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr158303 : Nat.Prime 158303 := 
  lucas 5 [2, 79151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1899637 : Nat.Prime 1899637 := 
  lucas 6 [2, 2, 3, 158303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr158303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr729380823247 : Nat.Prime 729380823247 := 
  lucas 3 [2, 3, 3, 83, 257, 1899637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr83, pr257, pr1899637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1047304065864725671 : Extra.Classified 1047304065864725671 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 478627, 729380823247] ⟨pr3, pr478627, pr729380823247, trivial⟩ (by decide +kernel)⟩
theorem pr5077 : Nat.Prime 5077 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr351361 : Nat.Prime 351361 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr212801 : Nat.Prime 212801 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 5, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr425603 : Nat.Prime 425603 := 
  lucas 2 [2, 212801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr212801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr39155477 : Nat.Prime 39155477 := 
  lucas 2 [2, 2, 23, 425603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr425603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1047718218789872599 : Extra.Classified 1047718218789872599 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 5077, 351361, 39155477] ⟨pr3, pr5, pr5077, pr351361, pr39155477, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1568041 : Nat.Prime 1568041 := 
  lucas 7 [2, 2, 2, 3, 5, 73, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr73, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3908089 : Nat.Prime 3908089 := 
  lucas 14 [2, 2, 2, 3, 3, 3, 3, 37, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr37, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24512175134597 : Nat.Prime 24512175134597 := 
  lucas 2 [2, 2, 1568041, 3908089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1568041, pr3908089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1047870974828887157 : Extra.Classified 1047870974828887157 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 31, 197, 24512175134597] ⟨pr7, pr31, pr197, pr24512175134597, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr14747 : Nat.Prime 14747 := 
  lucas 2 [2, 73, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2617 : Nat.Prime 2617 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr12072553479383 : Nat.Prime 12072553479383 := 
  lucas 5 [2, 11, 59, 241, 2617, 14747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr59, pr241, pr2617, pr14747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313886390463959 : Nat.Prime 313886390463959 := 
  lucas 11 [2, 13, 12072553479383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr12072553479383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr209676108829924613 : Nat.Prime 209676108829924613 := 
  lucas 2 [2, 2, 167, 313886390463959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr167, pr313886390463959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1048380544149623129 : Extra.Classified 1048380544149623129 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 209676108829924613] ⟨pr5, pr209676108829924613, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr1282817 : Nat.Prime 1282817 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 5011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr218822923861 : Nat.Prime 218822923861 := 
  lucas 6 [2, 2, 3, 5, 2843, 1282817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr2843, pr1282817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr50766918335753 : Nat.Prime 50766918335753 := 
  lucas 3 [2, 2, 2, 29, 218822923861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr218822923861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1048387630551635459 : Extra.Classified 1048387630551635459 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [107, 193, 50766918335753] ⟨pr107, pr193, pr50766918335753, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr5869 : Nat.Prime 5869 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr500909 : Nat.Prime 500909 := 
  lucas 2 [2, 2, 97, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr753719775937 : Nat.Prime 753719775937 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 17, 461, 500909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr461, pr500909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1048388783498898473 : Extra.Classified 1048388783498898473 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 79, 5869, 753719775937] ⟨pr3, pr79, pr5869, pr753719775937, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr157627 : Nat.Prime 157627 := 
  lucas 2 [2, 3, 3, 3, 3, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9049 : Nat.Prime 9049 := by norm_num
theorem pr31056169 : Nat.Prime 31056169 := 
  lucas 58 [2, 2, 2, 3, 11, 13, 9049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr13, pr9049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214660240129 : Nat.Prime 214660240129 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 31056169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr31056169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1048923739795246757 : Extra.Classified 1048923739795246757 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [31, 157627, 214660240129] ⟨pr31, pr157627, pr214660240129, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr6547 : Nat.Prime 6547 := by norm_num
theorem pr26189 : Nat.Prime 26189 := 
  lucas 2 [2, 2, 6547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr17067703 : Nat.Prime 17067703 := 
  lucas 3 [2, 3, 23, 337, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr337, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1052487266095532173 : Extra.Classified 1052487266095532173 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 53, 59, 251, 26189, 17067703] ⟨pr3, pr53, pr59, pr251, pr26189, pr17067703, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr247680131 : Nat.Prime 247680131 := 
  lucas 2 [2, 5, 47, 53, 61, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr53, pr61, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053043626193906657 : Extra.Classified 1053043626193906657 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [47, 59, 443, 3461, 247680131] ⟨pr47, pr59, pr443, pr3461, pr247680131, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr33329 : Nat.Prime 33329 := 
  lucas 3 [2, 2, 2, 2, 2083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr17597003 : Nat.Prime 17597003 := 
  lucas 2 [2, 19, 311, 1489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr311, pr1489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1830088313 : Nat.Prime 1830088313 := 
  lucas 5 [2, 2, 2, 13, 17597003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr17597003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053200896101130891 : Extra.Classified 1053200896101130891 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [31, 557, 33329, 1830088313] ⟨pr31, pr557, pr33329, pr1830088313, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr522115113229 : Nat.Prime 522115113229 := 
  lucas 2 [2, 2, 3, 67, 197, 839, 3929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr67, pr197, pr839, pr3929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2562540975727933 : Nat.Prime 2562540975727933 := 
  lucas 2 [2, 2, 3, 409, 522115113229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr409, pr522115113229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053204341024181487 : Extra.Classified 1053204341024181487 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 137, 2562540975727933] ⟨pr3, pr137, pr2562540975727933, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr66067 : Nat.Prime 66067 := 
  lucas 3 [2, 3, 7, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1867 : Nat.Prime 1867 := by norm_num
theorem pr14517793 : Nat.Prime 14517793 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 1867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr1867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58071173 : Nat.Prime 58071173 := 
  lucas 2 [2, 2, 14517793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr14517793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr116142347 : Nat.Prime 116142347 := 
  lucas 2 [2, 58071173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr58071173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr696854083 : Nat.Prime 696854083 := 
  lucas 2 [2, 3, 116142347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr116142347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4181124499 : Nat.Prime 4181124499 := 
  lucas 2 [2, 3, 696854083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr696854083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053281585226227053 : Extra.Classified 1053281585226227053 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 31, 41, 66067, 4181124499] ⟨pr3, pr31, pr41, pr66067, pr4181124499, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr490697 : Nat.Prime 490697 := 
  lucas 3 [2, 2, 2, 83, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr4919 : Nat.Prime 4919 := by norm_num
theorem pr433729506268757 : Nat.Prime 433729506268757 := 
  lucas 2 [2, 2, 167, 269, 4919, 490697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr167, pr269, pr4919, pr490697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053528970726827137 : Extra.Classified 1053528970726827137 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 347, 433729506268757] ⟨pr7, pr347, pr433729506268757, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr92311 : Nat.Prime 92311 := 
  lucas 7 [2, 3, 5, 17, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr1149587 : Nat.Prime 1149587 := 
  lucas 2 [2, 23, 67, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr67, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167839703 : Nat.Prime 167839703 := 
  lucas 5 [2, 73, 1149587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr1149587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1053849031572697123 : Extra.Classified 1053849031572697123 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 41, 79, 92311, 167839703] ⟨pr3, pr7, pr41, pr79, pr92311, pr167839703, trivial⟩ (by decide +kernel)⟩
theorem pr6011 : Nat.Prime 6011 := by norm_num
theorem pr101778253 : Nat.Prime 101778253 := 
  lucas 2 [2, 2, 3, 17, 83, 6011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr83, pr6011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33967 : Nat.Prime 33967 := 
  lucas 3 [2, 3, 3, 3, 17, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr339671 : Nat.Prime 339671 := 
  lucas 17 [2, 5, 33967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr33967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22418287 : Nat.Prime 22418287 := 
  lucas 3 [2, 3, 11, 339671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr339671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1479606943 : Nat.Prime 1479606943 := 
  lucas 3 [2, 3, 11, 22418287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr22418287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1054142668496474057 : Extra.Classified 1054142668496474057 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 101778253, 1479606943] ⟨pr7, pr101778253, pr1479606943, trivial⟩ (by decide +kernel)⟩
theorem pr18041 : Nat.Prime 18041 := 
  lucas 3 [2, 2, 2, 5, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11907061 : Nat.Prime 11907061 := 
  lucas 2 [2, 2, 3, 5, 11, 18041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr18041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142884733 : Nat.Prime 142884733 := 
  lucas 2 [2, 2, 3, 11907061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11907061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr711757 : Nat.Prime 711757 := 
  lucas 2 [2, 2, 3, 3, 17, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr102493009 : Nat.Prime 102493009 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 711757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr711757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2459832217 : Nat.Prime 2459832217 := 
  lucas 5 [2, 2, 2, 3, 102493009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr102493009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1054417408652529191 : Extra.Classified 1054417408652529191 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 142884733, 2459832217] ⟨pr3, pr142884733, pr2459832217, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr5683 : Nat.Prime 5683 := by norm_num
theorem pr2898841471 : Nat.Prime 2898841471 := 
  lucas 6 [2, 3, 5, 7, 7, 347, 5683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr347, pr5683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52179146479 : Nat.Prime 52179146479 := 
  lucas 6 [2, 3, 3, 2898841471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2898841471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr235014875741417 : Nat.Prime 235014875741417 := 
  lucas 3 [2, 2, 2, 563, 52179146479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr563, pr52179146479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1054511747451738083 : Extra.Classified 1054511747451738083 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 641, 235014875741417] ⟨pr7, pr641, pr235014875741417, trivial⟩ (by decide +kernel)⟩
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr46375919 : Nat.Prime 46375919 := 
  lucas 7 [2, 83, 337, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr337, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92751839 : Nat.Prime 92751839 := 
  lucas 11 [2, 46375919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr46375919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75128989591 : Nat.Prime 75128989591 := 
  lucas 6 [2, 3, 3, 3, 3, 5, 92751839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr92751839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr12379 : Nat.Prime 12379 := 
  lucas 2 [2, 3, 2063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr351548226091561843 : Nat.Prime 351548226091561843 := 
  lucas 2 [2, 3, 3, 3, 7, 12379, 75128989591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr12379, pr75128989591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1054644678274686041 : Extra.Classified 1054644678274686041 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 351548226091561843] ⟨pr3, pr351548226091561843, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr6952441 : Nat.Prime 6952441 := 
  lucas 7 [2, 2, 2, 3, 5, 11, 23, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr23, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr319812287 : Nat.Prime 319812287 := 
  lucas 5 [2, 23, 6952441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr6952441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12152866907 : Nat.Prime 12152866907 := 
  lucas 2 [2, 19, 319812287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr319812287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10909 : Nat.Prime 10909 := 
  lucas 2 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr265151250176927 : Nat.Prime 265151250176927 := 
  lucas 5 [2, 10909, 12152866907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10909, pr12152866907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1055567126954346403 : Extra.Classified 1055567126954346403 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 1327, 265151250176927] ⟨pr3, pr1327, pr265151250176927, trivial⟩ (by decide +kernel)⟩
theorem pr11833 : Nat.Prime 11833 := 
  lucas 5 [2, 2, 2, 3, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr91459 : Nat.Prime 91459 := 
  lucas 2 [2, 3, 3, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr914591 : Nat.Prime 914591 := 
  lucas 13 [2, 5, 91459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr91459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr5119 : Nat.Prime 5119 := by norm_num
theorem pr13933919 : Nat.Prime 13933919 := 
  lucas 17 [2, 1361, 5119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1361, pr5119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1055584755268573583 : Extra.Classified 1055584755268573583 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 11833, 914591, 13933919] ⟨pr7, pr11833, pr914591, pr13933919, trivial⟩ (by decide +kernel)⟩
theorem pr1769473 : Nat.Prime 1769473 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7077893 : Nat.Prime 7077893 := 
  lucas 2 [2, 2, 1769473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1769473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr312401 : Nat.Prime 312401 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 11, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr11, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr624803 : Nat.Prime 624803 := 
  lucas 2 [2, 312401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr312401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7105259717 : Nat.Prime 7105259717 := 
  lucas 2 [2, 2, 2843, 624803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2843, pr624803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1056095628296861909 : Extra.Classified 1056095628296861909 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 7077893, 7105259717] ⟨pr3, pr7, pr7077893, pr7105259717, trivial⟩ (by decide +kernel)⟩
theorem pr13903 : Nat.Prime 13903 := 
  lucas 3 [2, 3, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr52879 : Nat.Prime 52879 := 
  lucas 3 [2, 3, 7, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4261 : Nat.Prime 4261 := by norm_num
theorem pr479047187 : Nat.Prime 479047187 := 
  lucas 2 [2, 67, 839, 4261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr839, pr4261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1056553043423066473 : Extra.Classified 1056553043423066473 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 13903, 52879, 479047187] ⟨pr3, pr13903, pr52879, pr479047187, trivial⟩ (by decide +kernel)⟩
theorem pr297403 : Nat.Prime 297403 := 
  lucas 2 [2, 3, 7, 73, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr73, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1189613 : Nat.Prime 1189613 := 
  lucas 2 [2, 2, 297403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr297403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23792261 : Nat.Prime 23792261 := 
  lucas 3 [2, 2, 5, 1189613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1189613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1812509 : Nat.Prime 1812509 := 
  lucas 2 [2, 2, 31, 47, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr47, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467627323 : Nat.Prime 467627323 := 
  lucas 2 [2, 3, 43, 1812509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr1812509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1056961575356997881 : Extra.Classified 1056961575356997881 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 19, 23792261, 467627323] ⟨pr5, pr19, pr23792261, pr467627323, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1047138461028283873, 1047304065864725671, 1047718218789872599, 1047870974828887157, 1048380544149623129, 1048387630551635459, 1048388783498898473, 1048923739795246757, 1052487266095532173, 1053043626193906657, 1053200896101130891, 1053204341024181487, 1053281585226227053, 1053528970726827137, 1053849031572697123, 1054142668496474057, 1054417408652529191, 1054511747451738083, 1054644678274686041, 1055567126954346403, 1055584755268573583, 1056095628296861909, 1056553043423066473, 1056961575356997881]
theorem checked : Safe Extra.Classified entries :=
  cons item1047138461028283873 (
  cons item1047304065864725671 (
  cons item1047718218789872599 (
  cons item1047870974828887157 (
  cons item1048380544149623129 (
  cons item1048387630551635459 (
  cons item1048388783498898473 (
  cons item1048923739795246757 (
  cons item1052487266095532173 (
  cons item1053043626193906657 (
  cons item1053200896101130891 (
  cons item1053204341024181487 (
  cons item1053281585226227053 (
  cons item1053528970726827137 (
  cons item1053849031572697123 (
  cons item1054142668496474057 (
  cons item1054417408652529191 (
  cons item1054511747451738083 (
  cons item1054644678274686041 (
  cons item1055567126954346403 (
  cons item1055584755268573583 (
  cons item1056095628296861909 (
  cons item1056553043423066473 (
  cons item1056961575356997881 (nil))))))))))))))))))))))))
end Sieve.Check15b56
