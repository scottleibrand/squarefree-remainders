import Extra
namespace Sieve.Check15b124
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr22669 : Nat.Prime 22669 := 
  lucas 2 [2, 2, 3, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr9391 : Nat.Prime 9391 := by norm_num
theorem pr2141149 : Nat.Prime 2141149 := 
  lucas 2 [2, 2, 3, 19, 9391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr9391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1986986273 : Nat.Prime 1986986273 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 2141149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr2141149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr59609588191 : Nat.Prime 59609588191 := 
  lucas 6 [2, 3, 5, 1986986273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1986986273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1072972587439 : Nat.Prime 1072972587439 := 
  lucas 3 [2, 3, 3, 59609588191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59609588191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr30043232448293 : Nat.Prime 30043232448293 := 
  lucas 2 [2, 2, 7, 1072972587439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1072972587439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2043150109111062067 : Extra.Classified 2043150109111062067 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 22669, 30043232448293] ⟨pr3, pr22669, pr30043232448293, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr73009 : Nat.Prime 73009 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1314163 : Nat.Prime 1314163 := 
  lucas 2 [2, 3, 3, 73009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr73009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1821429919 : Nat.Prime 1821429919 := 
  lucas 3 [2, 3, 3, 7, 11, 1314163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr1314163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2043826160573925641 : Extra.Classified 2043826160573925641 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 89, 233, 1061, 1821429919] ⟨pr3, pr17, pr89, pr233, pr1061, pr1821429919, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr110491 : Nat.Prime 110491 := 
  lucas 2 [2, 3, 5, 29, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr29, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19751 : Nat.Prime 19751 := 
  lucas 7 [2, 5, 5, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4364615483 : Nat.Prime 4364615483 := 
  lucas 2 [2, 19751, 110491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19751, pr110491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2043841856011098691 : Extra.Classified 2043841856011098691 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 13, 17, 421, 719, 4364615483] ⟨pr7, pr13, pr17, pr421, pr719, pr4364615483, trivial⟩ (by decide +kernel)⟩
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr9014059 : Nat.Prime 9014059 := 
  lucas 2 [2, 3, 3, 3, 79, 2113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr79, pr2113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1009574609 : Nat.Prime 1009574609 := 
  lucas 3 [2, 2, 2, 2, 7, 9014059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr9014059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr255713 : Nat.Prime 255713 := 
  lucas 3 [2, 2, 2, 2, 2, 61, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr61, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23014171 : Nat.Prime 23014171 := 
  lucas 3 [2, 3, 3, 5, 255713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr255713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr185876181510273113 : Nat.Prime 185876181510273113 := 
  lucas 3 [2, 2, 2, 23014171, 1009574609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23014171, pr1009574609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2044637996613008339 : Extra.Classified 2044637996613008339 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 185876181510273113] ⟨pr11, pr185876181510273113, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr632993 : Nat.Prime 632993 := 
  lucas 3 [2, 2, 2, 2, 2, 131, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr131, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5501 : Nat.Prime 5501 := by norm_num
theorem pr11003 : Nat.Prime 11003 := 
  lucas 2 [2, 5501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr352097 : Nat.Prime 352097 := 
  lucas 3 [2, 2, 2, 2, 2, 11003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr634747818642209 : Nat.Prime 634747818642209 := 
  lucas 3 [2, 2, 2, 2, 2, 89, 352097, 632993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr89, pr352097, pr632993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2046426967302481817 : Nat.Prime 2046426967302481817 := 
  lucas 3 [2, 2, 2, 13, 31, 634747818642209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr31, pr634747818642209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2046426967302481849 : Extra.Classified 2046426967302481849 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2046426967302481817] ⟨pr2046426967302481817, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr11807801 : Nat.Prime 11807801 := 
  lucas 3 [2, 2, 2, 5, 5, 43, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr43, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr4193633 : Nat.Prime 4193633 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 4519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr4519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4126534873 : Nat.Prime 4126534873 := 
  lucas 5 [2, 2, 2, 3, 41, 4193633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr4193633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292351815599665639 : Nat.Prime 292351815599665639 := 
  lucas 3 [2, 3, 11807801, 4126534873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11807801, pr4126534873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2046462709197659537 : Extra.Classified 2046462709197659537 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 292351815599665639] ⟨pr7, pr292351815599665639, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr6577 : Nat.Prime 6577 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr147456341 : Nat.Prime 147456341 := 
  lucas 2 [2, 2, 5, 19, 59, 6577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr59, pr6577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2047387318143141881 : Extra.Classified 2047387318143141881 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 11, 53, 89, 109, 491, 147456341] ⟨pr5, pr11, pr53, pr89, pr109, pr491, pr147456341, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr4651 : Nat.Prime 4651 := by norm_num
theorem pr46511 : Nat.Prime 46511 := 
  lucas 11 [2, 5, 4651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1209287 : Nat.Prime 1209287 := 
  lucas 5 [2, 13, 46511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr46511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr7454045069 : Nat.Prime 7454045069 := 
  lucas 2 [2, 2, 23, 67, 1209287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr67, pr1209287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr462150794279 : Nat.Prime 462150794279 := 
  lucas 11 [2, 31, 7454045069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr7454045069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2048669642411762449 : Extra.Classified 2048669642411762449 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 107, 2437, 462150794279] ⟨pr17, pr107, pr2437, pr462150794279, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4617601 : Nat.Prime 4617601 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr75539 : Nat.Prime 75539 := 
  lucas 2 [2, 179, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6007 : Nat.Prime 6007 := by norm_num
theorem pr907525547 : Nat.Prime 907525547 := 
  lucas 2 [2, 6007, 75539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6007, pr75539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2049198937069495331 : Extra.Classified 2049198937069495331 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 163, 4617601, 907525547] ⟨pr3, pr163, pr4617601, pr907525547, trivial⟩ (by decide +kernel)⟩
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr27427 : Nat.Prime 27427 := 
  lucas 5 [2, 3, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr17810561 : Nat.Prime 17810561 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 17, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr17, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35621123 : Nat.Prime 35621123 := 
  lucas 2 [2, 17810561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17810561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2049395471181713099 : Extra.Classified 2049395471181713099 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 41, 7309, 27427, 35621123] ⟨pr7, pr41, pr7309, pr27427, pr35621123, trivial⟩ (by decide +kernel)⟩
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr6053 : Nat.Prime 6053 := by norm_num
theorem pr5096627 : Nat.Prime 5096627 := 
  lucas 2 [2, 421, 6053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr421, pr6053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372019542053069 : Nat.Prime 372019542053069 := 
  lucas 2 [2, 2, 7, 13, 41, 67, 73, 5096627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr41, pr67, pr73, pr5096627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2049455657170357249 : Extra.Classified 2049455657170357249 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 787, 372019542053069] ⟨pr7, pr787, pr372019542053069, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr12941 : Nat.Prime 12941 := 
  lucas 2 [2, 2, 5, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr388231 : Nat.Prime 388231 := 
  lucas 3 [2, 3, 5, 12941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr12941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2329387 : Nat.Prime 2329387 := 
  lucas 2 [2, 3, 388231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr388231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr300821 : Nat.Prime 300821 := 
  lucas 2 [2, 2, 5, 13, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr13931 : Nat.Prime 13931 := 
  lucas 2 [2, 5, 7, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41907373511 : Nat.Prime 41907373511 := 
  lucas 17 [2, 5, 13931, 300821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13931, pr300821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2049988312274023921 : Extra.Classified 2049988312274023921 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 2329387, 41907373511] ⟨pr3, pr7, pr2329387, pr41907373511, trivial⟩ (by decide +kernel)⟩
theorem pr155473 : Nat.Prime 155473 := 
  lucas 11 [2, 2, 2, 2, 3, 41, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr41, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr261327802624501 : Nat.Prime 261327802624501 := 
  lucas 6 [2, 2, 3, 5, 5, 5, 41, 151, 181, 155473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr41, pr151, pr181, pr155473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18815601788964073 : Nat.Prime 18815601788964073 := 
  lucas 5 [2, 2, 2, 3, 3, 261327802624501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr261327802624501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2050900594997084021 : Extra.Classified 2050900594997084021 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [109, 18815601788964073] ⟨pr109, pr18815601788964073, trivial⟩ (by decide +kernel)⟩
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr10627 : Nat.Prime 10627 := 
  lucas 5 [2, 3, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr129229 : Nat.Prime 129229 := 
  lucas 2 [2, 2, 3, 11, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15554183619059 : Nat.Prime 15554183619059 := 
  lucas 2 [2, 7, 809, 10627, 129229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr809, pr10627, pr129229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2051301289865119987 : Extra.Classified 2051301289865119987 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [43, 3067, 15554183619059] ⟨pr43, pr3067, pr15554183619059, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr224527 : Nat.Prime 224527 := 
  lucas 5 [2, 3, 23, 1627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr1627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59275129 : Nat.Prime 59275129 := 
  lucas 17 [2, 2, 2, 3, 11, 224527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr224527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237100517 : Nat.Prime 237100517 := 
  lucas 2 [2, 2, 59275129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59275129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr711301551001 : Nat.Prime 711301551001 := 
  lucas 7 [2, 2, 2, 3, 5, 5, 5, 237100517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr237100517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8535618612013 : Nat.Prime 8535618612013 := 
  lucas 5 [2, 2, 3, 711301551001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr711301551001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2051373756643696307 : Extra.Classified 2051373756643696307 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 13, 19, 139, 8535618612013] ⟨pr7, pr13, pr19, pr139, pr8535618612013, trivial⟩ (by decide +kernel)⟩
theorem pr4079 : Nat.Prime 4079 := by norm_num
theorem pr57107 : Nat.Prime 57107 := 
  lucas 2 [2, 7, 4079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr50651 : Nat.Prime 50651 := 
  lucas 2 [2, 5, 5, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3323 : Nat.Prime 3323 := by norm_num
theorem pr46523 : Nat.Prime 46523 := 
  lucas 5 [2, 7, 3323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97697106823781587 : Nat.Prime 97697106823781587 := 
  lucas 2 [2, 3, 11, 11, 46523, 50651, 57107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr46523, pr50651, pr57107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2051639243299413391 : Extra.Classified 2051639243299413391 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 97697106823781587] ⟨pr3, pr7, pr97697106823781587, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr845309 : Nat.Prime 845309 := 
  lucas 2 [2, 2, 17, 31, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr31, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr366102041 : Nat.Prime 366102041 := 
  lucas 6 [2, 2, 2, 5, 23, 383, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr383, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62237346971 : Nat.Prime 62237346971 := 
  lucas 7 [2, 5, 17, 366102041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr366102041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2051781791697652529 : Extra.Classified 2051781791697652529 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 13, 845309, 62237346971] ⟨pr3, pr13, pr845309, pr62237346971, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr17573 : Nat.Prime 17573 := 
  lucas 2 [2, 2, 23, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr35932361 : Nat.Prime 35932361 := 
  lucas 7 [2, 2, 2, 5, 79, 83, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr79, pr83, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr23353016331677 : Nat.Prime 23353016331677 := 
  lucas 2 [2, 2, 47, 3457, 35932361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr3457, pr35932361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2051912779982801653 : Extra.Classified 2051912779982801653 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 17573, 23353016331677] ⟨pr5, pr17573, pr23353016331677, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr9135811 : Nat.Prime 9135811 := 
  lucas 12 [2, 3, 3, 5, 83, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr83, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr255802709 : Nat.Prime 255802709 := 
  lucas 2 [2, 2, 7, 9135811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr9135811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr479369672217239 : Nat.Prime 479369672217239 := 
  lucas 11 [2, 11, 103, 827, 255802709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr103, pr827, pr255802709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5752436066606869 : Nat.Prime 5752436066606869 := 
  lucas 6 [2, 2, 3, 479369672217239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr479369672217239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2053619675778654281 : Extra.Classified 2053619675778654281 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 5752436066606869] ⟨pr3, pr7, pr17, pr5752436066606869, trivial⟩ (by decide +kernel)⟩
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr317857 : Nat.Prime 317857 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 7, 11, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr11, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1271429 : Nat.Prime 1271429 := 
  lucas 2 [2, 2, 317857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr317857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr91529 : Nat.Prime 91529 := 
  lucas 3 [2, 2, 2, 17, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183059 : Nat.Prime 183059 := 
  lucas 2 [2, 91529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr91529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3661181 : Nat.Prime 3661181 := 
  lucas 3 [2, 2, 5, 183059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr183059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2054402900508712027 : Extra.Classified 2054402900508712027 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 131, 1123, 1271429, 3661181] ⟨pr3, pr131, pr1123, pr1271429, pr3661181, trivial⟩ (by decide +kernel)⟩
theorem pr5783 : Nat.Prime 5783 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr1962731 : Nat.Prime 1962731 := 
  lucas 2 [2, 5, 7, 11, 2549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr2549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr305024099249 : Nat.Prime 305024099249 := 
  lucas 3 [2, 2, 2, 2, 11, 883, 1962731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr883, pr1962731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2055006836339867579 : Extra.Classified 2055006836339867579 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 233, 5783, 305024099249] ⟨pr5, pr233, pr5783, pr305024099249, trivial⟩ (by decide +kernel)⟩
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr19979 : Nat.Prime 19979 := 
  lucas 2 [2, 7, 1427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr24809 : Nat.Prime 24809 := 
  lucas 6 [2, 2, 2, 7, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr3127417 : Nat.Prime 3127417 := 
  lucas 7 [2, 2, 2, 3, 311, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr311, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2017290297179 : Nat.Prime 2017290297179 := 
  lucas 2 [2, 13, 24809, 3127417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr24809, pr3127417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2055475585214301307 : Extra.Classified 2055475585214301307 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 19979, 2017290297179] ⟨pr3, pr17, pr19979, pr2017290297179, trivial⟩ (by decide +kernel)⟩
theorem pr11939 : Nat.Prime 11939 := 
  lucas 2 [2, 47, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr329993 : Nat.Prime 329993 := 
  lucas 3 [2, 2, 2, 13, 19, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr19, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8627 : Nat.Prime 8627 := by norm_num
theorem pr1035241 : Nat.Prime 1035241 := 
  lucas 31 [2, 2, 2, 3, 5, 8627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr8627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8198934799513 : Nat.Prime 8198934799513 := 
  lucas 5 [2, 2, 2, 3, 329993, 1035241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr329993, pr1035241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2055628733999099879 : Extra.Classified 2055628733999099879 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 11939, 8198934799513] ⟨pr3, pr7, pr11939, pr8198934799513, trivial⟩ (by decide +kernel)⟩
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr1977817 : Nat.Prime 1977817 := 
  lucas 5 [2, 2, 2, 3, 23, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12511 : Nat.Prime 12511 := 
  lucas 3 [2, 3, 3, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12836287 : Nat.Prime 12836287 := 
  lucas 3 [2, 3, 3, 3, 19, 12511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr12511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10397392471 : Nat.Prime 10397392471 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 12836287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr12836287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1039739247101 : Nat.Prime 1039739247101 := 
  lucas 2 [2, 2, 5, 5, 10397392471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr10397392471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2056413958483558549 : Extra.Classified 2056413958483558549 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1977817, 1039739247101] ⟨pr1977817, pr1039739247101, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2043150109111062067, 2043826160573925641, 2043841856011098691, 2044637996613008339, 2046426967302481849, 2046462709197659537, 2047387318143141881, 2048669642411762449, 2049198937069495331, 2049395471181713099, 2049455657170357249, 2049988312274023921, 2050900594997084021, 2051301289865119987, 2051373756643696307, 2051639243299413391, 2051781791697652529, 2051912779982801653, 2053619675778654281, 2054402900508712027, 2055006836339867579, 2055475585214301307, 2055628733999099879, 2056413958483558549]
theorem checked : Safe Extra.Classified entries :=
  cons item2043150109111062067 (
  cons item2043826160573925641 (
  cons item2043841856011098691 (
  cons item2044637996613008339 (
  cons item2046426967302481849 (
  cons item2046462709197659537 (
  cons item2047387318143141881 (
  cons item2048669642411762449 (
  cons item2049198937069495331 (
  cons item2049395471181713099 (
  cons item2049455657170357249 (
  cons item2049988312274023921 (
  cons item2050900594997084021 (
  cons item2051301289865119987 (
  cons item2051373756643696307 (
  cons item2051639243299413391 (
  cons item2051781791697652529 (
  cons item2051912779982801653 (
  cons item2053619675778654281 (
  cons item2054402900508712027 (
  cons item2055006836339867579 (
  cons item2055475585214301307 (
  cons item2055628733999099879 (
  cons item2056413958483558549 (nil))))))))))))))))))))))))
end Sieve.Check15b124
