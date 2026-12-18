import Extra
namespace Sieve.Check15b46
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13159 : Nat.Prime 13159 := 
  lucas 3 [2, 3, 3, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31741 : Nat.Prime 31741 := 
  lucas 6 [2, 2, 3, 5, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr296713 : Nat.Prime 296713 := 
  lucas 5 [2, 2, 2, 3, 3, 13, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr154290761 : Nat.Prime 154290761 := 
  lucas 3 [2, 2, 2, 5, 13, 296713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr296713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr308581523 : Nat.Prime 308581523 := 
  lucas 2 [2, 154290761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr154290761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item902217922713690871 : Extra.Classified 902217922713690871 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 13159, 31741, 308581523] ⟨pr7, pr13159, pr31741, pr308581523, trivial⟩ (by decide +kernel)⟩
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr31657 : Nat.Prime 31657 := 
  lucas 5 [2, 2, 2, 3, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4457 : Nat.Prime 4457 := by norm_num
theorem pr374389 : Nat.Prime 374389 := 
  lucas 2 [2, 2, 3, 7, 4457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr4457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1497557 : Nat.Prime 1497557 := 
  lucas 2 [2, 2, 374389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr374389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1653302929 : Nat.Prime 1653302929 := 
  lucas 7 [2, 2, 2, 2, 3, 23, 1497557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr1497557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item902579343648722741 : Extra.Classified 902579343648722741 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 3449, 31657, 1653302929] ⟨pr5, pr3449, pr31657, pr1653302929, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr48163 : Nat.Prime 48163 := 
  lucas 3 [2, 3, 23, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr12119333 : Nat.Prime 12119333 := 
  lucas 2 [2, 2, 29, 191, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr191, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item903083190629692927 : Extra.Classified 903083190629692927 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 71, 283, 48163, 12119333] ⟨pr7, pr11, pr71, pr283, pr48163, pr12119333, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4021 : Nat.Prime 4021 := by norm_num
theorem pr184967 : Nat.Prime 184967 := 
  lucas 5 [2, 23, 4021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr4021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr771769 : Nat.Prime 771769 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 3, 3, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2091599324120197 : Nat.Prime 2091599324120197 := 
  lucas 5 [2, 2, 3, 3, 11, 37, 184967, 771769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr37, pr184967, pr771769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8366397296480789 : Nat.Prime 8366397296480789 := 
  lucas 2 [2, 2, 2091599324120197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2091599324120197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150595151336654203 : Nat.Prime 150595151336654203 := 
  lucas 2 [2, 3, 3, 8366397296480789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr8366397296480789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr903570908019925219 : Nat.Prime 903570908019925219 := 
  lucas 2 [2, 3, 150595151336654203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr150595151336654203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item903570908019925223 : Extra.Classified 903570908019925223 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [903570908019925219] ⟨pr903570908019925219, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr121081 : Nat.Prime 121081 := 
  lucas 19 [2, 2, 2, 3, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr639506010679 : Nat.Prime 639506010679 := 
  lucas 3 [2, 3, 193, 4561, 121081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr193, pr4561, pr121081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr21014167510911941 : Nat.Prime 21014167510911941 := 
  lucas 2 [2, 2, 5, 31, 53, 639506010679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr53, pr639506010679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item903609202969213591 : Extra.Classified 903609202969213591 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [43, 21014167510911941] ⟨pr43, pr21014167510911941, trivial⟩ (by decide +kernel)⟩
theorem pr9419 : Nat.Prime 9419 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr9198727 : Nat.Prime 9198727 := 
  lucas 17 [2, 3, 419, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr419, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr11273 : Nat.Prime 11273 := 
  lucas 3 [2, 2, 2, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr96023653010147 : Nat.Prime 96023653010147 := 
  lucas 2 [2, 463, 11273, 9198727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr463, pr11273, pr9198727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item904446787702574657 : Extra.Classified 904446787702574657 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [9419, 96023653010147] ⟨pr9419, pr96023653010147, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr29221 : Nat.Prime 29221 := 
  lucas 2 [2, 2, 3, 5, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3541 : Nat.Prime 3541 := by norm_num
theorem pr885251 : Nat.Prime 885251 := 
  lucas 6 [2, 5, 5, 5, 3541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr3541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr10330868546989 : Nat.Prime 10330868546989 := 
  lucas 6 [2, 2, 3, 11, 211, 419, 885251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr211, pr419, pr885251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item905634929434696771 : Extra.Classified 905634929434696771 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 29221, 10330868546989] ⟨pr3, pr29221, pr10330868546989, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr366263659 : Nat.Prime 366263659 := 
  lucas 2 [2, 3, 3, 89, 97, 2357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr89, pr97, pr2357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199247430497 : Nat.Prime 199247430497 := 
  lucas 5 [2, 2, 2, 2, 2, 17, 366263659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr17, pr366263659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3955061495365451 : Nat.Prime 3955061495365451 := 
  lucas 2 [2, 5, 5, 397, 199247430497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr397, pr199247430497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item905709082438688287 : Extra.Classified 905709082438688287 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [229, 3955061495365451] ⟨pr229, pr3955061495365451, trivial⟩ (by decide +kernel)⟩
theorem pr14621 : Nat.Prime 14621 := 
  lucas 2 [2, 2, 5, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1929973 : Nat.Prime 1929973 := 
  lucas 2 [2, 2, 3, 11, 14621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr14621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7719893 : Nat.Prime 7719893 := 
  lucas 2 [2, 2, 1929973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1929973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr47297 : Nat.Prime 47297 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr5588518927 : Nat.Prime 5588518927 := 
  lucas 21 [2, 3, 47, 419, 47297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr419, pr47297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item905998131043213079 : Extra.Classified 905998131043213079 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 7719893, 5588518927] ⟨pr3, pr7, pr7719893, pr5588518927, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1447951 : Nat.Prime 1447951 := 
  lucas 3 [2, 3, 5, 5, 7, 7, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr7, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1373132475929 : Nat.Prime 1373132475929 := 
  lucas 3 [2, 2, 2, 17, 19, 367, 1447951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr19, pr367, pr1447951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item906315493749797531 : Extra.Classified 906315493749797531 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 101, 1307, 1373132475929] ⟨pr5, pr101, pr1307, pr1373132475929, trivial⟩ (by decide +kernel)⟩
theorem pr3853 : Nat.Prime 3853 := by norm_num
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr37459369 : Nat.Prime 37459369 := 
  lucas 14 [2, 2, 2, 3, 3, 3, 61, 2843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr61, pr2843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr181752858389 : Nat.Prime 181752858389 := 
  lucas 2 [2, 2, 1213, 37459369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1213, pr37459369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item906880423567798271 : Extra.Classified 906880423567798271 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 37, 3853, 181752858389] ⟨pr5, pr7, pr37, pr3853, pr181752858389, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr438761 : Nat.Prime 438761 := 
  lucas 3 [2, 2, 2, 5, 7, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326298658003 : Nat.Prime 326298658003 := 
  lucas 3 [2, 3, 17, 23, 317, 438761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr23, pr317, pr438761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item907086449446305797 : Extra.Classified 907086449446305797 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [853, 3259, 326298658003] ⟨pr853, pr3259, pr326298658003, trivial⟩ (by decide +kernel)⟩
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr23909 : Nat.Prime 23909 := 
  lucas 2 [2, 2, 43, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47819 : Nat.Prime 47819 := 
  lucas 2 [2, 23909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2539 : Nat.Prime 2539 := by norm_num
theorem pr25391 : Nat.Prime 25391 := 
  lucas 7 [2, 5, 2539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2862981690815131 : Nat.Prime 2862981690815131 := 
  lucas 3 [2, 3, 5, 53, 1483, 25391, 47819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr53, pr1483, pr25391, pr47819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item907565195988397039 : Extra.Classified 907565195988397039 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [317, 2862981690815131] ⟨pr317, pr2862981690815131, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr11383 : Nat.Prime 11383 := 
  lucas 5 [2, 3, 7, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889579 : Nat.Prime 1889579 := 
  lucas 2 [2, 83, 11383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr11383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2063 : Nat.Prime 2063 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr261633787 : Nat.Prime 261633787 := 
  lucas 2 [2, 3, 23, 919, 2063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr919, pr2063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1569802723 : Nat.Prime 1569802723 := 
  lucas 2 [2, 3, 261633787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr261633787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9418816339 : Nat.Prime 9418816339 := 
  lucas 2 [2, 3, 1569802723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1569802723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item907677475510599427 : Extra.Classified 907677475510599427 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 1889579, 9418816339] ⟨pr3, pr17, pr1889579, pr9418816339, trivial⟩ (by decide +kernel)⟩
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr5119 : Nat.Prime 5119 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr84017 : Nat.Prime 84017 := 
  lucas 3 [2, 2, 2, 2, 59, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr59, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr164831 : Nat.Prime 164831 := 
  lucas 7 [2, 5, 53, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item908751918261165059 : Extra.Classified 908751918261165059 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 4273, 5119, 84017, 164831] ⟨pr3, pr4273, pr5119, pr84017, pr164831, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr26371 : Nat.Prime 26371 := 
  lucas 3 [2, 3, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr172392949 : Nat.Prime 172392949 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 3, 7, 13, 1949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr13, pr1949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr302966158235300719 : Nat.Prime 302966158235300719 := 
  lucas 3 [2, 3, 29, 383, 26371, 172392949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr383, pr26371, pr172392949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item908898474705902221 : Extra.Classified 908898474705902221 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 302966158235300719] ⟨pr3, pr302966158235300719, trivial⟩ (by decide +kernel)⟩
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr139501 : Nat.Prime 139501 := 
  lucas 6 [2, 2, 3, 3, 5, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5580041 : Nat.Prime 5580041 := 
  lucas 3 [2, 2, 2, 5, 139501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr139501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr9210679 : Nat.Prime 9210679 := 
  lucas 3 [2, 3, 673, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr673, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item909451626471463153 : Extra.Classified 909451626471463153 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 3539, 5580041, 9210679] ⟨pr5, pr3539, pr5580041, pr9210679, trivial⟩ (by decide +kernel)⟩
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr14207 : Nat.Prime 14207 := 
  lucas 5 [2, 7103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113657 : Nat.Prime 113657 := 
  lucas 3 [2, 2, 2, 14207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr14207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27277681 : Nat.Prime 27277681 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 113657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr113657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr87084929 : Nat.Prime 87084929 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 83, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr83, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item909806891743976591 : Extra.Classified 909806891743976591 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [383, 27277681, 87084929] ⟨pr383, pr27277681, pr87084929, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr3041 : Nat.Prime 3041 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr21863 : Nat.Prime 21863 := 
  lucas 5 [2, 17, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1224329 : Nat.Prime 1224329 := 
  lucas 3 [2, 2, 2, 7, 21863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr21863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53870477 : Nat.Prime 53870477 := 
  lucas 2 [2, 2, 11, 1224329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1224329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1939337173 : Nat.Prime 1939337173 := 
  lucas 2 [2, 2, 3, 3, 53870477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr53870477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item910241599686019283 : Extra.Classified 910241599686019283 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 17, 1297, 3041, 1939337173] ⟨pr7, pr17, pr1297, pr3041, pr1939337173, trivial⟩ (by decide +kernel)⟩
theorem pr19001 : Nat.Prime 19001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr42323 : Nat.Prime 42323 := 
  lucas 2 [2, 7, 3023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75592856363 : Nat.Prime 75592856363 := 
  lucas 2 [2, 47, 19001, 42323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr19001, pr42323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9349 : Nat.Prime 9349 := by norm_num
theorem pr5653740913101497 : Nat.Prime 5653740913101497 := 
  lucas 3 [2, 2, 2, 9349, 75592856363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9349, pr75592856363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item910252287009341021 : Extra.Classified 910252287009341021 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 23, 5653740913101497] ⟨pr7, pr23, pr5653740913101497, trivial⟩ (by decide +kernel)⟩
theorem pr4591 : Nat.Prime 4591 := by norm_num
theorem pr107309 : Nat.Prime 107309 := 
  lucas 2 [2, 2, 139, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr139, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr6939649 : Nat.Prime 6939649 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item912834838687974689 : Extra.Classified 912834838687974689 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 89, 4591, 107309, 6939649] ⟨pr3, pr89, pr4591, pr107309, pr6939649, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr334423 : Nat.Prime 334423 := 
  lucas 5 [2, 3, 3, 3, 11, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr12577 : Nat.Prime 12577 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1781506897 : Nat.Prime 1781506897 := 
  lucas 10 [2, 2, 2, 2, 3, 13, 227, 12577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr227, pr12577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item913325958596655787 : Extra.Classified 913325958596655787 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 73, 334423, 1781506897] ⟨pr3, pr7, pr73, pr334423, pr1781506897, trivial⟩ (by decide +kernel)⟩
theorem pr10267 : Nat.Prime 10267 := 
  lucas 2 [2, 3, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11719 : Nat.Prime 11719 := 
  lucas 6 [2, 3, 3, 3, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22571 : Nat.Prime 22571 := 
  lucas 6 [2, 5, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1155377710033 : Nat.Prime 1155377710033 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 13, 11719, 22571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr13, pr11719, pr22571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item913394247065986639 : Extra.Classified 913394247065986639 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11, 10267, 1155377710033] ⟨pr7, pr11, pr10267, pr1155377710033, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr114031 : Nat.Prime 114031 := 
  lucas 6 [2, 3, 3, 5, 7, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12315349 : Nat.Prime 12315349 := 
  lucas 2 [2, 2, 3, 3, 3, 114031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr114031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49261397 : Nat.Prime 49261397 := 
  lucas 2 [2, 2, 12315349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12315349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr689659559 : Nat.Prime 689659559 := 
  lucas 7 [2, 7, 49261397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr49261397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr53762424715036181 : Nat.Prime 53762424715036181 := 
  lucas 10 [2, 2, 5, 11, 13, 97, 281, 689659559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr97, pr281, pr689659559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item913961220155615081 : Extra.Classified 913961220155615081 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [17, 53762424715036181] ⟨pr17, pr53762424715036181, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [902217922713690871, 902579343648722741, 903083190629692927, 903570908019925223, 903609202969213591, 904446787702574657, 905634929434696771, 905709082438688287, 905998131043213079, 906315493749797531, 906880423567798271, 907086449446305797, 907565195988397039, 907677475510599427, 908751918261165059, 908898474705902221, 909451626471463153, 909806891743976591, 910241599686019283, 910252287009341021, 912834838687974689, 913325958596655787, 913394247065986639, 913961220155615081]
theorem checked : Safe Extra.Classified entries :=
  cons item902217922713690871 (
  cons item902579343648722741 (
  cons item903083190629692927 (
  cons item903570908019925223 (
  cons item903609202969213591 (
  cons item904446787702574657 (
  cons item905634929434696771 (
  cons item905709082438688287 (
  cons item905998131043213079 (
  cons item906315493749797531 (
  cons item906880423567798271 (
  cons item907086449446305797 (
  cons item907565195988397039 (
  cons item907677475510599427 (
  cons item908751918261165059 (
  cons item908898474705902221 (
  cons item909451626471463153 (
  cons item909806891743976591 (
  cons item910241599686019283 (
  cons item910252287009341021 (
  cons item912834838687974689 (
  cons item913325958596655787 (
  cons item913394247065986639 (
  cons item913961220155615081 (nil))))))))))))))))))))))))
end Sieve.Check15b46
