import Extra
namespace Sieve.Check15b90
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr3272651 : Nat.Prime 3272651 := 
  lucas 2 [2, 5, 5, 29, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr29, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6545303 : Nat.Prime 6545303 := 
  lucas 5 [2, 3272651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3272651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr538487 : Nat.Prime 538487 := 
  lucas 5 [2, 13, 139, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr139, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42294726918733 : Nat.Prime 42294726918733 := 
  lucas 2 [2, 2, 3, 538487, 6545303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr538487, pr6545303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1537963154945888087 : Extra.Classified 1537963154945888087 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 23, 31, 42294726918733] ⟨pr3, pr17, pr23, pr31, pr42294726918733, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr43951 : Nat.Prime 43951 := 
  lucas 6 [2, 3, 5, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr214209302815411 : Nat.Prime 214209302815411 := 
  lucas 10 [2, 3, 5, 7, 19, 29, 73, 577, 43951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr19, pr29, pr73, pr577, pr43951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1538237003517474583 : Extra.Classified 1538237003517474583 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [43, 167, 214209302815411] ⟨pr43, pr167, pr214209302815411, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr52662084091 : Nat.Prime 52662084091 := 
  lucas 11 [2, 3, 5, 7, 7, 11, 23, 37, 43, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr11, pr23, pr37, pr43, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90492945439451671 : Nat.Prime 90492945439451671 := 
  lucas 3 [2, 3, 3, 5, 61, 313, 52662084091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr61, pr313, pr52662084091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1538380072470678439 : Extra.Classified 1538380072470678439 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 90492945439451671] ⟨pr17, pr90492945439451671, trivial⟩ (by decide +kernel)⟩
theorem pr2543 : Nat.Prime 2543 := by norm_num
theorem pr35603 : Nat.Prime 35603 := 
  lucas 2 [2, 7, 2543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr427237 : Nat.Prime 427237 := 
  lucas 2 [2, 2, 3, 35603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr35603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr130021 : Nat.Prime 130021 := 
  lucas 2 [2, 2, 3, 5, 11, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr720443760581 : Nat.Prime 720443760581 := 
  lucas 2 [2, 2, 5, 17, 43, 379, 130021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr43, pr379, pr130021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1539001154696723489 : Extra.Classified 1539001154696723489 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 427237, 720443760581] ⟨pr5, pr427237, pr720443760581, trivial⟩ (by decide +kernel)⟩
theorem pr4289 : Nat.Prime 4289 := by norm_num
theorem pr1106563 : Nat.Prime 1106563 := 
  lucas 2 [2, 3, 43, 4289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr4289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16598445001 : Nat.Prime 16598445001 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 5, 5, 1106563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr1106563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr16731099773447993 : Nat.Prime 16731099773447993 := 
  lucas 3 [2, 2, 2, 163, 773, 16598445001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr163, pr773, pr16598445001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1539261179157215357 : Nat.Prime 1539261179157215357 := 
  lucas 2 [2, 2, 23, 16731099773447993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr16731099773447993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1539261179157215389 : Extra.Classified 1539261179157215389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1539261179157215357] ⟨pr1539261179157215357, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr110557 : Nat.Prime 110557 := 
  lucas 2 [2, 2, 3, 3, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr442229 : Nat.Prime 442229 := 
  lucas 2 [2, 2, 110557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr110557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3608195940649 : Nat.Prime 3608195940649 := 
  lucas 7 [2, 2, 2, 3, 3, 13, 23, 379, 442229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr23, pr379, pr442229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1539559476739877917 : Nat.Prime 1539559476739877917 := 
  lucas 2 [2, 2, 3, 31, 31, 37, 3608195940649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr31, pr37, pr3608195940649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1539559476739878941 : Extra.Classified 1539559476739878941 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1539559476739877917] ⟨pr1539559476739877917, trivial⟩ (by decide +kernel)⟩
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr142673 : Nat.Prime 142673 := 
  lucas 3 [2, 2, 2, 2, 37, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3607 : Nat.Prime 3607 := by norm_num
theorem pr4116972089 : Nat.Prime 4116972089 := 
  lucas 3 [2, 2, 2, 3607, 142673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3607, pr142673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1540630590044509181 : Extra.Classified 1540630590044509181 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 23, 31, 37, 2837, 4116972089] ⟨pr5, pr23, pr31, pr37, pr2837, pr4116972089, trivial⟩ (by decide +kernel)⟩
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr14503 : Nat.Prime 14503 := 
  lucas 3 [2, 3, 2417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr1393192139 : Nat.Prime 1393192139 := 
  lucas 2 [2, 13, 19, 19, 151, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr19, pr151, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1540686956849263183 : Extra.Classified 1540686956849263183 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 3631, 14503, 1393192139] ⟨pr3, pr7, pr3631, pr14503, pr1393192139, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr3491 : Nat.Prime 3491 := by norm_num
theorem pr849702419 : Nat.Prime 849702419 := 
  lucas 2 [2, 131, 929, 3491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr131, pr929, pr3491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2158244144261 : Nat.Prime 2158244144261 := 
  lucas 2 [2, 2, 5, 127, 849702419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr127, pr849702419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1541303580891560879 : Extra.Classified 1541303580891560879 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 31, 1097, 2158244144261] ⟨pr3, pr7, pr31, pr1097, pr2158244144261, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr18379 : Nat.Prime 18379 := 
  lucas 3 [2, 3, 3, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr61027 : Nat.Prime 61027 := 
  lucas 2 [2, 3, 7, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr19237 : Nat.Prime 19237 := 
  lucas 2 [2, 2, 3, 7, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76949 : Nat.Prime 76949 := 
  lucas 2 [2, 2, 19237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1541532373445697833 : Extra.Classified 1541532373445697833 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [53, 337, 18379, 61027, 76949] ⟨pr53, pr337, pr18379, pr61027, pr76949, trivial⟩ (by decide +kernel)⟩
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr77617 : Nat.Prime 77617 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 7, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15212933 : Nat.Prime 15212933 := 
  lucas 2 [2, 2, 7, 7, 77617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr77617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1541813718859164731 : Extra.Classified 1541813718859164731 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 17, 31, 37, 593, 1753, 15212933] ⟨pr5, pr17, pr31, pr37, pr593, pr1753, pr15212933, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr7451 : Nat.Prime 7451 := by norm_num
theorem pr89413 : Nat.Prime 89413 := 
  lucas 2 [2, 2, 3, 7451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr13537 : Nat.Prime 13537 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7741 : Nat.Prime 7741 := by norm_num
theorem pr3772437013 : Nat.Prime 3772437013 := 
  lucas 5 [2, 2, 3, 3, 7741, 13537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7741, pr13537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1541820746550839731 : Extra.Classified 1541820746550839731 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 653, 89413, 3772437013] ⟨pr7, pr653, pr89413, pr3772437013, trivial⟩ (by decide +kernel)⟩
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr120011 : Nat.Prime 120011 := 
  lucas 11 [2, 5, 11, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr21945342992057 : Nat.Prime 21945342992057 := 
  lucas 3 [2, 2, 2, 11, 433, 4799, 120011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr433, pr4799, pr120011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1541989525336901489 : Extra.Classified 1541989525336901489 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 13, 23, 47, 21945342992057] ⟨pr5, pr13, pr23, pr47, pr21945342992057, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr53107589 : Nat.Prime 53107589 := 
  lucas 2 [2, 2, 31, 359, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr359, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr3301 : Nat.Prime 3301 := by norm_num
theorem pr104872771 : Nat.Prime 104872771 := 
  lucas 3 [2, 3, 3, 5, 353, 3301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr353, pr3301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1542762585417875971 : Extra.Classified 1542762585417875971 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [277, 53107589, 104872771] ⟨pr277, pr53107589, pr104872771, trivial⟩ (by decide +kernel)⟩
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr63697 : Nat.Prime 63697 := 
  lucas 5 [2, 2, 2, 2, 3, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4283 : Nat.Prime 4283 := by norm_num
theorem pr85661 : Nat.Prime 85661 := 
  lucas 2 [2, 2, 5, 4283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr4283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23128471 : Nat.Prime 23128471 := 
  lucas 3 [2, 3, 3, 3, 5, 85661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr85661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1543355419386251389 : Extra.Classified 1543355419386251389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [313, 3347, 63697, 23128471] ⟨pr313, pr3347, pr63697, pr23128471, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr123077 : Nat.Prime 123077 := 
  lucas 2 [2, 2, 29, 1061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr1061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr50461571 : Nat.Prime 50461571 := 
  lucas 2 [2, 5, 41, 123077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr123077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43651 : Nat.Prime 43651 := 
  lucas 2 [2, 3, 3, 5, 5, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2273184372864073 : Nat.Prime 2273184372864073 := 
  lucas 5 [2, 2, 2, 3, 43, 43651, 50461571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr43, pr43651, pr50461571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1543492189174705823 : Extra.Classified 1543492189174705823 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 97, 2273184372864073] ⟨pr7, pr97, pr2273184372864073, trivial⟩ (by decide +kernel)⟩
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr2383 : Nat.Prime 2383 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr5507 : Nat.Prime 5507 := by norm_num
theorem pr1696157 : Nat.Prime 1696157 := 
  lucas 2 [2, 2, 7, 11, 5507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr5507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7663522280377 : Nat.Prime 7663522280377 := 
  lucas 5 [2, 2, 2, 3, 79, 2383, 1696157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr79, pr2383, pr1696157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214578623850557 : Nat.Prime 214578623850557 := 
  lucas 2 [2, 2, 7, 7663522280377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7663522280377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1544322355852458737 : Extra.Classified 1544322355852458737 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 2399, 214578623850557] ⟨pr3, pr2399, pr214578623850557, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr234382703 : Nat.Prime 234382703 := 
  lucas 5 [2, 47, 1327, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr1327, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr104534685539 : Nat.Prime 104534685539 := 
  lucas 2 [2, 223, 234382703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr234382703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1544623434302346623 : Extra.Classified 1544623434302346623 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 31, 149, 457, 104534685539] ⟨pr7, pr31, pr149, pr457, pr104534685539, trivial⟩ (by decide +kernel)⟩
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr3022703633 : Nat.Prime 3022703633 := 
  lucas 3 [2, 2, 2, 2, 13, 17, 53, 127, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr17, pr53, pr127, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr68434010251121 : Nat.Prime 68434010251121 := 
  lucas 3 [2, 2, 2, 2, 5, 283, 3022703633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr283, pr3022703633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1545445253501081927 : Extra.Classified 1545445253501081927 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 2053, 68434010251121] ⟨pr11, pr2053, pr68434010251121, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr246739 : Nat.Prime 246739 := 
  lucas 19 [2, 3, 17, 41, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr41, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2467391 : Nat.Prime 2467391 := 
  lucas 11 [2, 5, 246739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr246739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3517 : Nat.Prime 3517 := by norm_num
theorem pr36211033 : Nat.Prime 36211033 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 13, 3517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr13, pr3517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr125290174181 : Nat.Prime 125290174181 := 
  lucas 2 [2, 2, 5, 173, 36211033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr173, pr36211033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1545699240813160903 : Extra.Classified 1545699240813160903 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 2467391, 125290174181] ⟨pr5, pr2467391, pr125290174181, trivial⟩ (by decide +kernel)⟩
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr12793199 : Nat.Prime 12793199 := 
  lucas 11 [2, 11, 23, 131, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr131, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153518389 : Nat.Prime 153518389 := 
  lucas 2 [2, 2, 3, 12793199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr12793199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36537376583 : Nat.Prime 36537376583 := 
  lucas 7 [2, 7, 17, 153518389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr153518389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr676818363823493 : Nat.Prime 676818363823493 := 
  lucas 2 [2, 2, 11, 421, 36537376583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr421, pr36537376583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1546529961336681521 : Extra.Classified 1546529961336681521 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 457, 676818363823493] ⟨pr5, pr457, pr676818363823493, trivial⟩ (by decide +kernel)⟩
theorem pr95233 : Nat.Prime 95233 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr42169 : Nat.Prime 42169 := 
  lucas 11 [2, 2, 2, 3, 7, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421691 : Nat.Prime 421691 := 
  lucas 2 [2, 5, 42169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr42169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr12373 : Nat.Prime 12373 := 
  lucas 2 [2, 2, 3, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31305496459 : Nat.Prime 31305496459 := 
  lucas 2 [2, 3, 12373, 421691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12373, pr421691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1547303182681293517 : Extra.Classified 1547303182681293517 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 173, 95233, 31305496459] ⟨pr3, pr173, pr95233, pr31305496459, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr1135103 : Nat.Prime 1135103 := 
  lucas 5 [2, 389, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr389, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50734563689 : Nat.Prime 50734563689 := 
  lucas 3 [2, 2, 2, 37, 151, 1135103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr151, pr1135103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13190986559141 : Nat.Prime 13190986559141 := 
  lucas 2 [2, 2, 5, 13, 50734563689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr50734563689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1548344811325411471 : Extra.Classified 1548344811325411471 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [107, 1097, 13190986559141] ⟨pr107, pr1097, pr13190986559141, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr77263 : Nat.Prime 77263 := 
  lucas 5 [2, 3, 79, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr33071 : Nat.Prime 33071 := 
  lucas 11 [2, 5, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198427 : Nat.Prime 198427 := 
  lucas 2 [2, 3, 33071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr33071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88895297 : Nat.Prime 88895297 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7, 198427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr198427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1548359117764445333 : Extra.Classified 1548359117764445333 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 19, 113, 77263, 88895297] ⟨pr3, pr5, pr7, pr19, pr113, pr77263, pr88895297, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1537963154945888087, 1538237003517474583, 1538380072470678439, 1539001154696723489, 1539261179157215389, 1539559476739878941, 1540630590044509181, 1540686956849263183, 1541303580891560879, 1541532373445697833, 1541813718859164731, 1541820746550839731, 1541989525336901489, 1542762585417875971, 1543355419386251389, 1543492189174705823, 1544322355852458737, 1544623434302346623, 1545445253501081927, 1545699240813160903, 1546529961336681521, 1547303182681293517, 1548344811325411471, 1548359117764445333]
theorem checked : Safe Extra.Classified entries :=
  cons item1537963154945888087 (
  cons item1538237003517474583 (
  cons item1538380072470678439 (
  cons item1539001154696723489 (
  cons item1539261179157215389 (
  cons item1539559476739878941 (
  cons item1540630590044509181 (
  cons item1540686956849263183 (
  cons item1541303580891560879 (
  cons item1541532373445697833 (
  cons item1541813718859164731 (
  cons item1541820746550839731 (
  cons item1541989525336901489 (
  cons item1542762585417875971 (
  cons item1543355419386251389 (
  cons item1543492189174705823 (
  cons item1544322355852458737 (
  cons item1544623434302346623 (
  cons item1545445253501081927 (
  cons item1545699240813160903 (
  cons item1546529961336681521 (
  cons item1547303182681293517 (
  cons item1548344811325411471 (
  cons item1548359117764445333 (nil))))))))))))))))))))))))
end Sieve.Check15b90
