import Extra
namespace Sieve.Check15b101
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr10799 : Nat.Prime 10799 := 
  lucas 19 [2, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21599 : Nat.Prime 21599 := 
  lucas 7 [2, 10799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr820763 : Nat.Prime 820763 := 
  lucas 2 [2, 19, 21599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr21599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr128039029 : Nat.Prime 128039029 := 
  lucas 2 [2, 2, 3, 13, 820763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr820763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr1898258993 : Nat.Prime 1898258993 := 
  lucas 3 [2, 2, 2, 2, 7, 19, 337, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr19, pr337, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1701358667779665091 : Extra.Classified 1701358667779665091 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 128039029, 1898258993] ⟨pr7, pr128039029, pr1898258993, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr8641 : Nat.Prime 8641 := by norm_num
theorem pr41373109 : Nat.Prime 41373109 := 
  lucas 6 [2, 2, 3, 3, 7, 19, 8641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr19, pr8641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr220771 : Nat.Prime 220771 := 
  lucas 11 [2, 3, 3, 5, 11, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4856963 : Nat.Prime 4856963 := 
  lucas 2 [2, 11, 220771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr220771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3739861511 : Nat.Prime 3739861511 := 
  lucas 7 [2, 5, 7, 11, 4856963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr4856963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1702026677334601073 : Extra.Classified 1702026677334601073 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 41373109, 3739861511] ⟨pr11, pr41373109, pr3739861511, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr233201 : Nat.Prime 233201 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr23773 : Nat.Prime 23773 := 
  lucas 5 [2, 2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6276073 : Nat.Prime 6276073 := 
  lucas 5 [2, 2, 2, 3, 11, 23773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr23773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1702377955027148323 : Extra.Classified 1702377955027148323 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 7, 167, 199, 233201, 6276073] ⟨pr5, pr7, pr167, pr199, pr233201, pr6276073, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3035341 : Nat.Prime 3035341 := 
  lucas 14 [2, 2, 3, 3, 3, 5, 7, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr7, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr34499 : Nat.Prime 34499 := 
  lucas 2 [2, 47, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15317557 : Nat.Prime 15317557 := 
  lucas 5 [2, 2, 3, 37, 34499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr34499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr560898302227 : Nat.Prime 560898302227 := 
  lucas 2 [2, 3, 17, 359, 15317557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr359, pr15317557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1702517613580020791 : Extra.Classified 1702517613580020791 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [3035341, 560898302227] ⟨pr3035341, pr560898302227, trivial⟩ (by decide +kernel)⟩
theorem pr4783 : Nat.Prime 4783 := by norm_num
theorem pr456457 : Nat.Prime 456457 := 
  lucas 5 [2, 2, 2, 3, 7, 11, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6599 : Nat.Prime 6599 := by norm_num
theorem pr3919807 : Nat.Prime 3919807 := 
  lucas 3 [2, 3, 3, 3, 11, 6599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr6599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1703013195424733039 : Extra.Classified 1703013195424733039 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [199, 4783, 456457, 3919807] ⟨pr199, pr4783, pr456457, pr3919807, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr460793 : Nat.Prime 460793 := 
  lucas 3 [2, 2, 2, 239, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr239, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr5909209433 : Nat.Prime 5909209433 := 
  lucas 3 [2, 2, 2, 7, 229, 460793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr229, pr460793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2481867961861 : Nat.Prime 2481867961861 := 
  lucas 2 [2, 2, 3, 5, 7, 5909209433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr5909209433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1703487158586421177 : Extra.Classified 1703487158586421177 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 109, 2099, 2481867961861] ⟨pr3, pr109, pr2099, pr2481867961861, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr660521 : Nat.Prime 660521 := 
  lucas 3 [2, 2, 2, 5, 7, 7, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr7, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr34819 : Nat.Prime 34819 := 
  lucas 2 [2, 3, 7, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4003 : Nat.Prime 4003 := by norm_num
theorem pr557521829 : Nat.Prime 557521829 := 
  lucas 2 [2, 2, 4003, 34819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4003, pr34819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6628587768232363 : Nat.Prime 6628587768232363 := 
  lucas 2 [2, 3, 3, 660521, 557521829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr660521, pr557521829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1703547056435717803 : Extra.Classified 1703547056435717803 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [257, 6628587768232363] ⟨pr257, pr6628587768232363, trivial⟩ (by decide +kernel)⟩
theorem pr2251 : Nat.Prime 2251 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr77477 : Nat.Prime 77477 := 
  lucas 2 [2, 2, 7, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33625019 : Nat.Prime 33625019 := 
  lucas 6 [2, 7, 31, 77477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr31, pr77477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14283571821011 : Nat.Prime 14283571821011 := 
  lucas 2 [2, 5, 107, 397, 33625019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr107, pr397, pr33625019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1704072968962079429 : Extra.Classified 1704072968962079429 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [53, 2251, 14283571821011] ⟨pr53, pr2251, pr14283571821011, trivial⟩ (by decide +kernel)⟩
theorem pr16963 : Nat.Prime 16963 := 
  lucas 2 [2, 3, 11, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr712447 : Nat.Prime 712447 := 
  lucas 5 [2, 3, 7, 16963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr16963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr419609 : Nat.Prime 419609 := 
  lucas 3 [2, 2, 2, 7, 59, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr59, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11392384351 : Nat.Prime 11392384351 := 
  lucas 3 [2, 3, 5, 5, 181, 419609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr181, pr419609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68354306107 : Nat.Prime 68354306107 := 
  lucas 3 [2, 3, 11392384351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11392384351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1704458711305484527 : Extra.Classified 1704458711305484527 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 712447, 68354306107] ⟨pr5, pr7, pr712447, pr68354306107, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr25121 : Nat.Prime 25121 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1055083 : Nat.Prime 1055083 := 
  lucas 3 [2, 3, 7, 25121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr25121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28909274201 : Nat.Prime 28909274201 := 
  lucas 6 [2, 2, 2, 5, 5, 137, 1055083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr137, pr1055083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145949 : Nat.Prime 145949 := 
  lucas 2 [2, 2, 11, 31, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr31, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16877118641446997 : Nat.Prime 16877118641446997 := 
  lucas 2 [2, 2, 145949, 28909274201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr145949, pr28909274201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1704588982786163081 : Extra.Classified 1704588982786163081 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [101, 16877118641446997] ⟨pr101, pr16877118641446997, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr8953631 : Nat.Prime 8953631 := 
  lucas 11 [2, 5, 7, 37, 3457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr37, pr3457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13394631977 : Nat.Prime 13394631977 := 
  lucas 3 [2, 2, 2, 11, 17, 8953631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr17, pr8953631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8663 : Nat.Prime 8663 := by norm_num
theorem pr39684892311328843 : Nat.Prime 39684892311328843 := 
  lucas 3 [2, 3, 3, 19, 8663, 13394631977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr8663, pr13394631977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1706450369387156633 : Extra.Classified 1706450369387156633 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [43, 39684892311328843] ⟨pr43, pr39684892311328843, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr35507 : Nat.Prime 35507 := 
  lucas 2 [2, 41, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr213043 : Nat.Prime 213043 := 
  lucas 2 [2, 3, 35507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr35507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5431 : Nat.Prime 5431 := by norm_num
theorem pr6942219199 : Nat.Prime 6942219199 := 
  lucas 6 [2, 3, 5431, 213043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5431, pr213043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4808458705995361 : Nat.Prime 4808458705995361 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 5, 13, 37, 6942219199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr13, pr37, pr6942219199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1707002840628354179 : Extra.Classified 1707002840628354179 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 71, 4808458705995361] ⟨pr5, pr71, pr4808458705995361, trivial⟩ (by decide +kernel)⟩
theorem pr1320901 : Nat.Prime 1320901 := 
  lucas 6 [2, 2, 3, 5, 5, 7, 17, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr7, pr17, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr561173 : Nat.Prime 561173 := 
  lucas 2 [2, 2, 239, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr239, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86153523653 : Nat.Prime 86153523653 := 
  lucas 2 [2, 2, 7, 5483, 561173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr5483, pr561173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1707004133201574391 : Extra.Classified 1707004133201574391 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 1320901, 86153523653] ⟨pr3, pr5, pr1320901, pr86153523653, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr48953 : Nat.Prime 48953 := 
  lucas 3 [2, 2, 2, 29, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67359329 : Nat.Prime 67359329 := 
  lucas 3 [2, 2, 2, 2, 2, 43, 48953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr43, pr48953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18187018831 : Nat.Prime 18187018831 := 
  lucas 3 [2, 3, 3, 3, 5, 67359329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr67359329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1715690608441217 : Nat.Prime 1715690608441217 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 11, 67, 18187018831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr67, pr18187018831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1707112155399011939 : Extra.Classified 1707112155399011939 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 199, 1715690608441217] ⟨pr5, pr199, pr1715690608441217, trivial⟩ (by decide +kernel)⟩
theorem pr16921 : Nat.Prime 16921 := 
  lucas 17 [2, 2, 2, 3, 3, 5, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9829 : Nat.Prime 9829 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr436750179967 : Nat.Prime 436750179967 := 
  lucas 3 [2, 3, 3, 37, 137, 487, 9829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr137, pr487, pr9829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1707147702696191233 : Extra.Classified 1707147702696191233 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 11, 16921, 436750179967] ⟨pr3, pr7, pr11, pr16921, pr436750179967, trivial⟩ (by decide +kernel)⟩
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr2784347 : Nat.Prime 2784347 := 
  lucas 2 [2, 773, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr773, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr13889441 : Nat.Prime 13889441 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 47, 1847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr47, pr1847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83336647 : Nat.Prime 83336647 := 
  lucas 3 [2, 3, 13889441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13889441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1708032771097851773 : Extra.Classified 1708032771097851773 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [17, 433, 2784347, 83336647] ⟨pr17, pr433, pr2784347, pr83336647, trivial⟩ (by decide +kernel)⟩
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr580681571 : Nat.Prime 580681571 := 
  lucas 6 [2, 5, 7, 61, 239, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr61, pr239, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr21499 : Nat.Prime 21499 := 
  lucas 3 [2, 3, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149808877139149 : Nat.Prime 149808877139149 := 
  lucas 11 [2, 2, 3, 21499, 580681571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr21499, pr580681571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1708570243771994857 : Extra.Classified 1708570243771994857 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 2281, 149808877139149] ⟨pr5, pr2281, pr149808877139149, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr116257 : Nat.Prime 116257 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 7, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24679035961 : Nat.Prime 24679035961 := 
  lucas 7 [2, 2, 2, 3, 5, 29, 61, 116257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr29, pr61, pr116257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3257632746853 : Nat.Prime 3257632746853 := 
  lucas 2 [2, 2, 3, 11, 24679035961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr24679035961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18373048692250921 : Nat.Prime 18373048692250921 := 
  lucas 13 [2, 2, 2, 3, 5, 47, 3257632746853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr47, pr3257632746853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1708693528379335717 : Extra.Classified 1708693528379335717 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 31, 18373048692250921] ⟨pr3, pr31, pr18373048692250921, trivial⟩ (by decide +kernel)⟩
theorem pr2393 : Nat.Prime 2393 := by norm_num
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr283776299 : Nat.Prime 283776299 := 
  lucas 2 [2, 13, 2393, 4561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr2393, pr4561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr18223 : Nat.Prime 18223 := 
  lucas 3 [2, 3, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72893 : Nat.Prime 72893 := 
  lucas 2 [2, 2, 18223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr18223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709102703362690369 : Nat.Prime 1709102703362690369 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1291, 72893, 283776299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1291, pr72893, pr283776299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1709102703362690371 : Extra.Classified 1709102703362690371 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [1709102703362690369] ⟨pr1709102703362690369, trivial⟩ (by decide +kernel)⟩
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr990643 : Nat.Prime 990643 := 
  lucas 2 [2, 3, 41, 4027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr4027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr9234411311 : Nat.Prime 9234411311 := 
  lucas 13 [2, 5, 179, 1213, 4253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr179, pr1213, pr4253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1710676920855875953 : Extra.Classified 1710676920855875953 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 17, 990643, 9234411311] ⟨pr11, pr17, pr990643, pr9234411311, trivial⟩ (by decide +kernel)⟩
theorem pr20161 : Nat.Prime 20161 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr59617 : Nat.Prime 59617 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr31107594468181031 : Nat.Prime 31107594468181031 := 
  lucas 11 [2, 5, 79, 181, 181, 20161, 59617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr79, pr181, pr181, pr20161, pr59617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1710917695749958753 : Extra.Classified 1710917695749958753 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 11, 31107594468181031] ⟨pr5, pr11, pr31107594468181031, trivial⟩ (by decide +kernel)⟩
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr501089 : Nat.Prime 501089 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 2237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr2237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr654923 : Nat.Prime 654923 := 
  lucas 2 [2, 317, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr317, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6359302331 : Nat.Prime 6359302331 := 
  lucas 2 [2, 5, 971, 654923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr971, pr654923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1711191551361552499 : Extra.Classified 1711191551361552499 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 179, 501089, 6359302331] ⟨pr3, pr179, pr501089, pr6359302331, trivial⟩ (by decide +kernel)⟩
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr677687 : Nat.Prime 677687 := 
  lucas 5 [2, 167, 2029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr2029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4956602719 : Nat.Prime 4956602719 := 
  lucas 6 [2, 3, 23, 53, 677687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr53, pr677687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28996125906151 : Nat.Prime 28996125906151 := 
  lucas 6 [2, 3, 3, 5, 5, 13, 4956602719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr13, pr4956602719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100674549146156273 : Nat.Prime 100674549146156273 := 
  lucas 3 [2, 2, 2, 2, 7, 31, 28996125906151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr31, pr28996125906151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1711467335484660737 : Extra.Classified 1711467335484660737 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 100674549146156273] ⟨pr17, pr100674549146156273, trivial⟩ (by decide +kernel)⟩
theorem pr5077 : Nat.Prime 5077 := by norm_num
theorem pr2315113 : Nat.Prime 2315113 := 
  lucas 7 [2, 2, 2, 3, 19, 5077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr5077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr12428557 : Nat.Prime 12428557 := 
  lucas 2 [2, 2, 3, 7, 7, 23, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr23, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8699989901 : Nat.Prime 8699989901 := 
  lucas 2 [2, 2, 5, 5, 7, 12428557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr12428557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1712024076172274617 : Extra.Classified 1712024076172274617 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 17, 2315113, 8699989901] ⟨pr5, pr17, pr2315113, pr8699989901, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1701358667779665091, 1702026677334601073, 1702377955027148323, 1702517613580020791, 1703013195424733039, 1703487158586421177, 1703547056435717803, 1704072968962079429, 1704458711305484527, 1704588982786163081, 1706450369387156633, 1707002840628354179, 1707004133201574391, 1707112155399011939, 1707147702696191233, 1708032771097851773, 1708570243771994857, 1708693528379335717, 1709102703362690371, 1710676920855875953, 1710917695749958753, 1711191551361552499, 1711467335484660737, 1712024076172274617]
theorem checked : Safe Extra.Classified entries :=
  cons item1701358667779665091 (
  cons item1702026677334601073 (
  cons item1702377955027148323 (
  cons item1702517613580020791 (
  cons item1703013195424733039 (
  cons item1703487158586421177 (
  cons item1703547056435717803 (
  cons item1704072968962079429 (
  cons item1704458711305484527 (
  cons item1704588982786163081 (
  cons item1706450369387156633 (
  cons item1707002840628354179 (
  cons item1707004133201574391 (
  cons item1707112155399011939 (
  cons item1707147702696191233 (
  cons item1708032771097851773 (
  cons item1708570243771994857 (
  cons item1708693528379335717 (
  cons item1709102703362690371 (
  cons item1710676920855875953 (
  cons item1710917695749958753 (
  cons item1711191551361552499 (
  cons item1711467335484660737 (
  cons item1712024076172274617 (nil))))))))))))))))))))))))
end Sieve.Check15b101
