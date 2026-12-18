import Extra
namespace Sieve.Check15b58
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr9689621076581 : Nat.Prime 9689621076581 := 
  lucas 2 [2, 2, 5, 41, 457, 4721, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr457, pr4721, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr356791227281865583 : Nat.Prime 356791227281865583 := 
  lucas 3 [2, 3, 17, 19, 19, 9689621076581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr19, pr9689621076581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1070373681845596757 : Extra.Classified 1070373681845596757 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 356791227281865583] ⟨pr3, pr356791227281865583, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr127997 : Nat.Prime 127997 := 
  lucas 2 [2, 2, 11, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3187 : Nat.Prime 3187 := by norm_num
theorem pr127481 : Nat.Prime 127481 := 
  lucas 3 [2, 2, 2, 5, 3187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr3187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42068731 : Nat.Prime 42068731 := 
  lucas 3 [2, 3, 5, 11, 127481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr127481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1070736515623962191 : Extra.Classified 1070736515623962191 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 17, 557, 127997, 42068731] ⟨pr3, pr7, pr17, pr557, pr127997, pr42068731, trivial⟩ (by decide +kernel)⟩
theorem pr2633 : Nat.Prime 2633 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr357179 : Nat.Prime 357179 := 
  lucas 2 [2, 271, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr271, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr26683 : Nat.Prime 26683 := 
  lucas 2 [2, 3, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr162659569 : Nat.Prime 162659569 := 
  lucas 11 [2, 2, 2, 2, 3, 127, 26683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr127, pr26683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1070814968451730037 : Extra.Classified 1070814968451730037 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 2633, 357179, 162659569] ⟨pr7, pr2633, pr357179, pr162659569, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr151903 : Nat.Prime 151903 := 
  lucas 13 [2, 3, 3, 3, 29, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr29, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr175599869 : Nat.Prime 175599869 := 
  lucas 2 [2, 2, 17, 17, 151903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr17, pr151903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr1802005855679 : Nat.Prime 1802005855679 := 
  lucas 14 [2, 7, 733, 175599869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr733, pr175599869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1070966318141289649 : Extra.Classified 1070966318141289649 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 97, 557, 1802005855679] ⟨pr11, pr97, pr557, pr1802005855679, trivial⟩ (by decide +kernel)⟩
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr19919 : Nat.Prime 19919 := 
  lucas 7 [2, 23, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr277169 : Nat.Prime 277169 := 
  lucas 3 [2, 2, 2, 2, 17, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75389969 : Nat.Prime 75389969 := 
  lucas 3 [2, 2, 2, 2, 17, 277169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr277169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr16981 : Nat.Prime 16981 := 
  lucas 2 [2, 2, 3, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53768276670739 : Nat.Prime 53768276670739 := 
  lucas 10 [2, 3, 7, 16981, 75389969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr16981, pr75389969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1071010303004452189 : Extra.Classified 1071010303004452189 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [19919, 53768276670739] ⟨pr19919, pr53768276670739, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr7001 : Nat.Prime 7001 := by norm_num
theorem pr4159 : Nat.Prime 4159 := by norm_num
theorem pr21313760389 : Nat.Prime 21313760389 := 
  lucas 2 [2, 2, 3, 61, 4159, 7001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr61, pr4159, pr7001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1071248545084126333 : Extra.Classified 1071248545084126333 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 31, 61, 3797, 21313760389] ⟨pr7, pr31, pr61, pr3797, pr21313760389, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr8663 : Nat.Prime 8663 := by norm_num
theorem pr4002307 : Nat.Prime 4002307 := 
  lucas 5 [2, 3, 7, 11, 8663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr8663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr7710140260169 : Nat.Prime 7710140260169 := 
  lucas 3 [2, 2, 2, 113, 2131, 4002307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr113, pr2131, pr4002307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1071640104901149991 : Extra.Classified 1071640104901149991 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [131, 1061, 7710140260169] ⟨pr131, pr1061, pr7710140260169, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr734819 : Nat.Prime 734819 := 
  lucas 2 [2, 7, 73, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr73, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr27611 : Nat.Prime 27611 := 
  lucas 2 [2, 5, 11, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202890874091 : Nat.Prime 202890874091 := 
  lucas 2 [2, 5, 27611, 734819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr27611, pr734819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49911155026387 : Nat.Prime 49911155026387 := 
  lucas 3 [2, 3, 41, 202890874091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr202890874091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1072940099602243387 : Extra.Classified 1072940099602243387 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 37, 83, 49911155026387] ⟨pr7, pr37, pr83, pr49911155026387, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr6607 : Nat.Prime 6607 := by norm_num
theorem pr66071 : Nat.Prime 66071 := 
  lucas 22 [2, 5, 6607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1321421 : Nat.Prime 1321421 := 
  lucas 2 [2, 2, 5, 66071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr66071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr4237759 : Nat.Prime 4237759 := 
  lucas 6 [2, 3, 3, 3, 3, 7, 37, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr37, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1074709048533438271 : Extra.Classified 1074709048533438271 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 73, 239, 1321421, 4237759] ⟨pr11, pr73, pr239, pr1321421, pr4237759, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1515026257 : Nat.Prime 1515026257 := 
  lucas 7 [2, 2, 2, 2, 3, 19, 61, 113, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr61, pr113, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr369666406709 : Nat.Prime 369666406709 := 
  lucas 2 [2, 2, 61, 1515026257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr1515026257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739332813419 : Nat.Prime 739332813419 := 
  lucas 2 [2, 369666406709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr369666406709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17743987522057 : Nat.Prime 17743987522057 := 
  lucas 5 [2, 2, 2, 3, 739332813419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr739332813419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12953110891101611 : Nat.Prime 12953110891101611 := 
  lucas 2 [2, 5, 73, 17743987522057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr17743987522057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1075108203961437809 : Extra.Classified 1075108203961437809 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [83, 12953110891101611] ⟨pr83, pr12953110891101611, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr3060241 : Nat.Prime 3060241 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 41, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr41, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6121 : Nat.Prime 6121 := by norm_num
theorem pr58896263 : Nat.Prime 58896263 := 
  lucas 5 [2, 17, 283, 6121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr283, pr6121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117792527 : Nat.Prime 117792527 := 
  lucas 5 [2, 58896263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr58896263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1076013459047739991 : Extra.Classified 1076013459047739991 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 199, 3060241, 117792527] ⟨pr3, pr5, pr199, pr3060241, pr117792527, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr3258113 : Nat.Prime 3258113 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6516227 : Nat.Prime 6516227 := 
  lucas 2 [2, 3258113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3258113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156389449 : Nat.Prime 156389449 := 
  lucas 7 [2, 2, 2, 3, 6516227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr6516227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2815010083 : Nat.Prime 2815010083 := 
  lucas 3 [2, 3, 3, 156389449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr156389449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr1076133950761850759 : Nat.Prime 1076133950761850759 := 
  lucas 7 [2, 163, 727, 1613, 2815010083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr727, pr1613, pr2815010083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1076133950761850887 : Extra.Classified 1076133950761850887 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1076133950761850759] ⟨pr1076133950761850759, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr333204241 : Nat.Prime 333204241 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 37, 157, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr37, pr157, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr24733 : Nat.Prime 24733 := 
  lucas 2 [2, 2, 3, 3, 3, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269193973 : Nat.Prime 269193973 := 
  lucas 2 [2, 2, 3, 907, 24733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr907, pr24733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1076358881462873917 : Nat.Prime 1076358881462873917 := 
  lucas 2 [2, 2, 3, 269193973, 333204241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr269193973, pr333204241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1076358881462874941 : Extra.Classified 1076358881462874941 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1076358881462873917] ⟨pr1076358881462873917, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr579829 : Nat.Prime 579829 := 
  lucas 2 [2, 2, 3, 211, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr211, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr30113 : Nat.Prime 30113 := 
  lucas 3 [2, 2, 2, 2, 2, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr123766116329 : Nat.Prime 123766116329 := 
  lucas 3 [2, 2, 2, 17, 47, 643, 30113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr47, pr643, pr30113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1076447751973916123 : Extra.Classified 1076447751973916123 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 579829, 123766116329] ⟨pr3, pr5, pr579829, pr123766116329, trivial⟩ (by decide +kernel)⟩
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr4129 : Nat.Prime 4129 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr17581 : Nat.Prime 17581 := 
  lucas 10 [2, 2, 3, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3551363 : Nat.Prime 3551363 := 
  lucas 2 [2, 101, 17581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr17581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198876329 : Nat.Prime 198876329 := 
  lucas 3 [2, 2, 2, 7, 3551363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr3551363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9943816451 : Nat.Prime 9943816451 := 
  lucas 6 [2, 5, 5, 198876329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr198876329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1076910757431549023 : Extra.Classified 1076910757431549023 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 1249, 4129, 9943816451] ⟨pr3, pr7, pr1249, pr4129, pr9943816451, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr23833 : Nat.Prime 23833 := 
  lucas 5 [2, 2, 2, 3, 3, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr953321 : Nat.Prime 953321 := 
  lucas 3 [2, 2, 2, 5, 23833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr18199 : Nat.Prime 18199 := 
  lucas 11 [2, 3, 3, 3, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr218389 : Nat.Prime 218389 := 
  lucas 2 [2, 2, 3, 18199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr18199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11356229 : Nat.Prime 11356229 := 
  lucas 2 [2, 2, 13, 218389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr218389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12151165031 : Nat.Prime 12151165031 := 
  lucas 11 [2, 5, 107, 11356229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr107, pr11356229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1077308354262169507 : Extra.Classified 1077308354262169507 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 953321, 12151165031] ⟨pr3, pr31, pr953321, pr12151165031, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr44549 : Nat.Prime 44549 := 
  lucas 2 [2, 2, 7, 37, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr3320059 : Nat.Prime 3320059 := 
  lucas 2 [2, 3, 7, 137, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr137, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13280237 : Nat.Prime 13280237 := 
  lucas 2 [2, 2, 3320059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3320059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22709205271 : Nat.Prime 22709205271 := 
  lucas 6 [2, 3, 3, 5, 19, 13280237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr13280237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1077431090682934891 : Extra.Classified 1077431090682934891 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 5, 71, 44549, 22709205271] ⟨pr3, pr5, pr71, pr44549, pr22709205271, trivial⟩ (by decide +kernel)⟩
theorem pr6221 : Nat.Prime 6221 := by norm_num
theorem pr200975627 : Nat.Prime 200975627 := 
  lucas 2 [2, 29, 557, 6221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr557, pr6221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr1787977493 : Nat.Prime 1787977493 := 
  lucas 3 [2, 2, 7, 37, 1093, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr37, pr1093, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1078019693152691381 : Extra.Classified 1078019693152691381 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 200975627, 1787977493] ⟨pr3, pr200975627, pr1787977493, trivial⟩ (by decide +kernel)⟩
theorem pr15887 : Nat.Prime 15887 := 
  lucas 5 [2, 13, 13, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8017 : Nat.Prime 8017 := by norm_num
theorem pr481021 : Nat.Prime 481021 := 
  lucas 2 [2, 2, 3, 5, 8017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr8017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2886127 : Nat.Prime 2886127 := 
  lucas 5 [2, 3, 481021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr481021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11544509 : Nat.Prime 11544509 := 
  lucas 2 [2, 2, 2886127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2886127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr715759559 : Nat.Prime 715759559 := 
  lucas 7 [2, 31, 11544509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr11544509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44377092659 : Nat.Prime 44377092659 := 
  lucas 2 [2, 31, 715759559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr715759559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr798787667863 : Nat.Prime 798787667863 := 
  lucas 3 [2, 3, 3, 44377092659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr44377092659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1078678872743857933 : Extra.Classified 1078678872743857933 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 17, 15887, 798787667863] ⟨pr5, pr17, pr15887, pr798787667863, trivial⟩ (by decide +kernel)⟩
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr1933 : Nat.Prime 1933 := by norm_num
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr53719 : Nat.Prime 53719 := 
  lucas 6 [2, 3, 7, 1279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97193142073 : Nat.Prime 97193142073 := 
  lucas 5 [2, 2, 2, 3, 3, 13, 1933, 53719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr1933, pr53719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1078860691423879141 : Extra.Classified 1078860691423879141 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 661, 2399, 97193142073] ⟨pr7, pr661, pr2399, pr97193142073, trivial⟩ (by decide +kernel)⟩
theorem pr647057 : Nat.Prime 647057 := 
  lucas 3 [2, 2, 2, 2, 37, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31237 : Nat.Prime 31237 := 
  lucas 6 [2, 2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr555792943913 : Nat.Prime 555792943913 := 
  lucas 3 [2, 2, 2, 29, 271, 283, 31237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr271, pr283, pr31237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1078889144728542187 : Extra.Classified 1078889144728542187 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 647057, 555792943913] ⟨pr3, pr647057, pr555792943913, trivial⟩ (by decide +kernel)⟩
theorem pr3119 : Nat.Prime 3119 := by norm_num
theorem pr249521 : Nat.Prime 249521 := 
  lucas 3 [2, 2, 2, 2, 5, 3119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr3119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7984673 : Nat.Prime 7984673 := 
  lucas 3 [2, 2, 2, 2, 2, 249521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr249521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr11299 : Nat.Prime 11299 := 
  lucas 3 [2, 3, 7, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2111557121 : Nat.Prime 2111557121 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 73, 11299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr73, pr11299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1079045960448411713 : Nat.Prime 1079045960448411713 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 7984673, 2111557121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr7984673, pr2111557121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079045960448411841 : Extra.Classified 1079045960448411841 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1079045960448411713] ⟨pr1079045960448411713, trivial⟩ (by decide +kernel)⟩
theorem pr6841 : Nat.Prime 6841 := by norm_num
theorem pr7374599 : Nat.Prime 7374599 := 
  lucas 7 [2, 7, 7, 11, 6841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr11, pr6841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3911 : Nat.Prime 3911 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr63154829 : Nat.Prime 63154829 := 
  lucas 2 [2, 2, 11, 367, 3911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr367, pr3911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079123145373119071 : Extra.Classified 1079123145373119071 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 331, 7374599, 63154829] ⟨pr7, pr331, pr7374599, pr63154829, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr23537 : Nat.Prime 23537 := 
  lucas 3 [2, 2, 2, 2, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4566179 : Nat.Prime 4566179 := 
  lucas 2 [2, 97, 23537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr23537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2191765921 : Nat.Prime 2191765921 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 5, 4566179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr4566179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3204361776503 : Nat.Prime 3204361776503 := 
  lucas 5 [2, 17, 43, 2191765921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr43, pr2191765921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359708835583120769 : Nat.Prime 359708835583120769 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 877, 3204361776503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr877, pr3204361776503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1079126506749362339 : Extra.Classified 1079126506749362339 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 359708835583120769] ⟨pr3, pr359708835583120769, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1070373681845596757, 1070736515623962191, 1070814968451730037, 1070966318141289649, 1071010303004452189, 1071248545084126333, 1071640104901149991, 1072940099602243387, 1074709048533438271, 1075108203961437809, 1076013459047739991, 1076133950761850887, 1076358881462874941, 1076447751973916123, 1076910757431549023, 1077308354262169507, 1077431090682934891, 1078019693152691381, 1078678872743857933, 1078860691423879141, 1078889144728542187, 1079045960448411841, 1079123145373119071, 1079126506749362339]
theorem checked : Safe Extra.Classified entries :=
  cons item1070373681845596757 (
  cons item1070736515623962191 (
  cons item1070814968451730037 (
  cons item1070966318141289649 (
  cons item1071010303004452189 (
  cons item1071248545084126333 (
  cons item1071640104901149991 (
  cons item1072940099602243387 (
  cons item1074709048533438271 (
  cons item1075108203961437809 (
  cons item1076013459047739991 (
  cons item1076133950761850887 (
  cons item1076358881462874941 (
  cons item1076447751973916123 (
  cons item1076910757431549023 (
  cons item1077308354262169507 (
  cons item1077431090682934891 (
  cons item1078019693152691381 (
  cons item1078678872743857933 (
  cons item1078860691423879141 (
  cons item1078889144728542187 (
  cons item1079045960448411841 (
  cons item1079123145373119071 (
  cons item1079126506749362339 (nil))))))))))))))))))))))))
end Sieve.Check15b58
