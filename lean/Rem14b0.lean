import Basic
namespace Sieve.Rem14b0
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr232607 : Nat.Prime 232607 := 
  lucas 5 [2, 11, 97, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr97, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1860857 : Nat.Prime 1860857 := 
  lucas 3 [2, 2, 2, 232607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr232607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr249311 : Nat.Prime 249311 := 
  lucas 29 [2, 5, 107, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr107, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94738181 : Nat.Prime 94738181 := 
  lucas 7 [2, 2, 5, 19, 249311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr249311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item176294207282141 : Certify.Good 14 176294207282141 :=
  ⟨10, by decide, by decide, by decide, success [1860857, 94738181] ⟨pr1860857, pr94738181, trivial⟩ (by decide +kernel)⟩
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr26479 : Nat.Prime 26479 := 
  lucas 3 [2, 3, 3, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr31663 : Nat.Prime 31663 := 
  lucas 3 [2, 3, 3, 1759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126653 : Nat.Prime 126653 := 
  lucas 2 [2, 2, 31663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287588455064399 : Nat.Prime 287588455064399 := 
  lucas 11 [2, 53, 809, 26479, 126653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr809, pr26479, pr126653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item287588455072591 : Certify.Good 14 287588455072591 :=
  ⟨13, by decide, by decide, by decide, success [287588455064399] ⟨pr287588455064399, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr39953 : Nat.Prime 39953 := 
  lucas 3 [2, 2, 2, 2, 11, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79907 : Nat.Prime 79907 := 
  lucas 2 [2, 39953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr3019 : Nat.Prime 3019 := by norm_num
theorem pr102647 : Nat.Prime 102647 := 
  lucas 5 [2, 17, 3019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr3019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item500507290059473 : Certify.Good 14 500507290059473 :=
  ⟨6, by decide, by decide, by decide, success [139, 439, 79907, 102647] ⟨pr139, pr439, pr79907, pr102647, trivial⟩ (by decide +kernel)⟩
theorem pr7129 : Nat.Prime 7129 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr532313 : Nat.Prime 532313 := 
  lucas 5 [2, 2, 2, 11, 23, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr23, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26615651 : Nat.Prime 26615651 := 
  lucas 2 [2, 5, 5, 532313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr532313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr53887005178037 : Nat.Prime 53887005178037 := 
  lucas 2 [2, 2, 71, 7129, 26615651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr7129, pr26615651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2963785284794083 : Certify.Good 14 2963785284794083 :=
  ⟨11, by decide, by decide, by decide, success [5, 11, 53887005178037] ⟨pr5, pr11, pr53887005178037, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr6427 : Nat.Prime 6427 := by norm_num
theorem pr64271 : Nat.Prime 64271 := 
  lucas 7 [2, 5, 6427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr8169971 : Nat.Prime 8169971 := 
  lucas 2 [2, 5, 37, 71, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr71, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3017704908692839 : Certify.Good 14 3017704908692839 :=
  ⟨9, by decide, by decide, by decide, success [7, 821, 64271, 8169971] ⟨pr7, pr821, pr64271, pr8169971, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr15565229 : Nat.Prime 15565229 := 
  lucas 2 [2, 2, 7, 29, 29, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr29, pr29, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31130459 : Nat.Prime 31130459 := 
  lucas 2 [2, 15565229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15565229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13323836453 : Nat.Prime 13323836453 := 
  lucas 2 [2, 2, 107, 31130459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr107, pr31130459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr3282726825290141 : Nat.Prime 3282726825290141 := 
  lucas 13 [2, 2, 5, 97, 127, 13323836453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr97, pr127, pr13323836453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3282726825290173 : Certify.Good 14 3282726825290173 :=
  ⟨5, by decide, by decide, by decide, success [3282726825290141] ⟨pr3282726825290141, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr137743 : Nat.Prime 137743 := 
  lucas 3 [2, 3, 11, 2087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr2087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr61630625977 : Nat.Prime 61630625977 := 
  lucas 10 [2, 2, 2, 3, 103, 181, 137743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr103, pr181, pr137743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19105494052871 : Nat.Prime 19105494052871 := 
  lucas 7 [2, 5, 31, 61630625977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr61630625977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item3801993316521457 : Certify.Good 14 3801993316521457 :=
  ⟨7, by decide, by decide, by decide, success [199, 19105494052871] ⟨pr199, pr19105494052871, trivial⟩ (by decide +kernel)⟩
theorem pr14543 : Nat.Prime 14543 := 
  lucas 5 [2, 11, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr2954470513 : Nat.Prime 2954470513 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 19, 191, 2423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr19, pr191, pr2423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4511520790412791 : Certify.Good 14 4511520790412791 :=
  ⟨12, by decide, by decide, by decide, success [3, 5, 7, 14543, 2954470513] ⟨pr3, pr5, pr7, pr14543, pr2954470513, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr3215929513 : Nat.Prime 3215929513 := 
  lucas 10 [2, 2, 2, 3, 19, 19, 107, 3469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr19, pr107, pr3469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4643657499944171 : Certify.Good 14 4643657499944171 :=
  ⟨8, by decide, by decide, by decide, success [5, 487, 593, 3215929513] ⟨pr5, pr487, pr593, pr3215929513, trivial⟩ (by decide +kernel)⟩
theorem pr1571 : Nat.Prime 1571 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr214003 : Nat.Prime 214003 := 
  lucas 2 [2, 3, 3, 3, 3, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30838260307 : Nat.Prime 30838260307 := 
  lucas 3 [2, 3, 7, 47, 73, 214003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr47, pr73, pr214003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr678256697192159 : Nat.Prime 678256697192159 := 
  lucas 7 [2, 7, 1571, 30838260307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1571, pr30838260307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item4747796880345121 : Certify.Good 14 4747796880345121 :=
  ⟨3, by decide, by decide, by decide, success [7, 678256697192159] ⟨pr7, pr678256697192159, trivial⟩ (by decide +kernel)⟩
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr18803 : Nat.Prime 18803 := 
  lucas 5 [2, 7, 17, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40840117 : Nat.Prime 40840117 := 
  lucas 2 [2, 2, 3, 181, 18803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr181, pr18803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2695447723 : Nat.Prime 2695447723 := 
  lucas 3 [2, 3, 11, 40840117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr40840117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6721581382442921 : Certify.Good 14 6721581382442921 :=
  ⟨2, by decide, by decide, by decide, success [17, 47, 3121, 2695447723] ⟨pr17, pr47, pr3121, pr2695447723, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr4969 : Nat.Prime 4969 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr2055486151 : Nat.Prime 2055486151 := 
  lucas 3 [2, 3, 3, 5, 5, 17, 89, 3019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr17, pr89, pr3019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item6832972447809923 : Certify.Good 14 6832972447809923 :=
  ⟨9, by decide, by decide, by decide, success [3, 223, 4969, 2055486151] ⟨pr3, pr223, pr4969, pr2055486151, trivial⟩ (by decide +kernel)⟩
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr58451 : Nat.Prime 58451 := 
  lucas 10 [2, 5, 5, 7, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr54426101 : Nat.Prime 54426101 := 
  lucas 2 [2, 2, 5, 5, 367, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr367, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item8051769134793589 : Certify.Good 14 8051769134793589 :=
  ⟨3, by decide, by decide, by decide, success [2531, 58451, 54426101] ⟨pr2531, pr58451, pr54426101, trivial⟩ (by decide +kernel)⟩
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr12161 : Nat.Prime 12161 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr124679 : Nat.Prime 124679 := 
  lucas 7 [2, 17, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997433 : Nat.Prime 997433 := 
  lucas 3 [2, 2, 2, 124679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr124679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item8495323788922121 : Certify.Good 14 8495323788922121 :=
  ⟨10, by decide, by decide, by decide, success [263, 2663, 12161, 997433] ⟨pr263, pr2663, pr12161, pr997433, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3466369 : Nat.Prime 3466369 := 
  lucas 31 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 17, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr17, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr34231 : Nat.Prime 34231 := 
  lucas 6 [2, 3, 5, 7, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45184921 : Nat.Prime 45184921 := 
  lucas 13 [2, 2, 2, 3, 5, 11, 34231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr34231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9241028955889123 : Certify.Good 14 9241028955889123 :=
  ⟨5, by decide, by decide, by decide, success [59, 3466369, 45184921] ⟨pr59, pr3466369, pr45184921, trivial⟩ (by decide +kernel)⟩
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr187513 : Nat.Prime 187513 := 
  lucas 5 [2, 2, 2, 3, 13, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr455726390964199 : Nat.Prime 455726390964199 := 
  lucas 3 [2, 3, 157, 1009, 2557, 187513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr1009, pr2557, pr187513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9570254210248187 : Certify.Good 14 9570254210248187 :=
  ⟨3, by decide, by decide, by decide, success [3, 7, 455726390964199] ⟨pr3, pr7, pr455726390964199, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr6211 : Nat.Prime 6211 := by norm_num
theorem pr10509013 : Nat.Prime 10509013 := 
  lucas 2 [2, 2, 3, 3, 47, 6211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr47, pr6211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141304188799 : Nat.Prime 141304188799 := 
  lucas 6 [2, 3, 3, 3, 3, 83, 10509013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr83, pr10509013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9579717479644589 : Certify.Good 14 9579717479644589 :=
  ⟨14, by decide, by decide, by decide, success [5, 7, 13, 149, 141304188799] ⟨pr5, pr7, pr13, pr149, pr141304188799, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr257657 : Nat.Prime 257657 := 
  lucas 3 [2, 2, 2, 7, 43, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr43, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3607199 : Nat.Prime 3607199 := 
  lucas 7 [2, 7, 257657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr257657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr2515397 : Nat.Prime 2515397 := 
  lucas 2 [2, 2, 13, 13, 61, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr13, pr61, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20123177 : Nat.Prime 20123177 := 
  lucas 3 [2, 2, 2, 2515397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2515397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160985417 : Nat.Prime 160985417 := 
  lucas 3 [2, 2, 2, 20123177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr20123177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item9872009398689223 : Certify.Good 14 9872009398689223 :=
  ⟨9, by decide, by decide, by decide, success [17, 3607199, 160985417] ⟨pr17, pr3607199, pr160985417, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr3229663 : Nat.Prime 3229663 := 
  lucas 3 [2, 3, 193, 2789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr193, pr2789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3326552891 : Nat.Prime 3326552891 := 
  lucas 2 [2, 5, 103, 3229663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr103, pr3229663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119755904077 : Nat.Prime 119755904077 := 
  lucas 17 [2, 2, 3, 3, 3326552891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3326552891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr256277634724781 : Nat.Prime 256277634724781 := 
  lucas 2 [2, 2, 5, 107, 119755904077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr107, pr119755904077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item10507383023716037 : Certify.Good 14 10507383023716037 :=
  ⟨4, by decide, by decide, by decide, success [41, 256277634724781] ⟨pr41, pr256277634724781, trivial⟩ (by decide +kernel)⟩
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr131449 : Nat.Prime 131449 := 
  lucas 14 [2, 2, 2, 3, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6257 : Nat.Prime 6257 := by norm_num
theorem pr237767 : Nat.Prime 237767 := 
  lucas 5 [2, 19, 6257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr6257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10267 : Nat.Prime 10267 := 
  lucas 2 [2, 3, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349079 : Nat.Prime 349079 := 
  lucas 11 [2, 17, 10267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr10267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item10910196884183321 : Certify.Good 14 10910196884183321 :=
  ⟨6, by decide, by decide, by decide, success [131449, 237767, 349079] ⟨pr131449, pr237767, pr349079, trivial⟩ (by decide +kernel)⟩
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr25771 : Nat.Prime 25771 := 
  lucas 2 [2, 3, 5, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33457 : Nat.Prime 33457 := 
  lucas 10 [2, 2, 2, 2, 3, 17, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr802969 : Nat.Prime 802969 := 
  lucas 7 [2, 2, 2, 3, 33457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr33457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6079 : Nat.Prime 6079 := by norm_num
theorem pr11069929763888249 : Nat.Prime 11069929763888249 := 
  lucas 3 [2, 2, 2, 11, 6079, 25771, 802969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr6079, pr25771, pr802969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item11069929763888377 : Certify.Good 14 11069929763888377 :=
  ⟨7, by decide, by decide, by decide, success [11069929763888249] ⟨pr11069929763888249, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr16349 : Nat.Prime 16349 := 
  lucas 2 [2, 2, 61, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1667599 : Nat.Prime 1667599 := 
  lucas 6 [2, 3, 17, 16349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr16349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr6631591 : Nat.Prime 6631591 := 
  lucas 6 [2, 3, 5, 7, 23, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr23, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66315911 : Nat.Prime 66315911 := 
  lucas 7 [2, 5, 6631591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6631591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item11611776421107857 : Certify.Good 14 11611776421107857 :=
  ⟨9, by decide, by decide, by decide, success [3, 5, 7, 1667599, 66315911] ⟨pr3, pr5, pr7, pr1667599, pr66315911, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [176294207282141, 287588455072591, 500507290059473, 2963785284794083, 3017704908692839, 3282726825290173, 3801993316521457, 4511520790412791, 4643657499944171, 4747796880345121, 6721581382442921, 6832972447809923, 8051769134793589, 8495323788922121, 9241028955889123, 9570254210248187, 9579717479644589, 9872009398689223, 10507383023716037, 10910196884183321, 11069929763888377, 11611776421107857]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item176294207282141 (
  cons item287588455072591 (
  cons item500507290059473 (
  cons item2963785284794083 (
  cons item3017704908692839 (
  cons item3282726825290173 (
  cons item3801993316521457 (
  cons item4511520790412791 (
  cons item4643657499944171 (
  cons item4747796880345121 (
  cons item6721581382442921 (
  cons item6832972447809923 (
  cons item8051769134793589 (
  cons item8495323788922121 (
  cons item9241028955889123 (
  cons item9570254210248187 (
  cons item9579717479644589 (
  cons item9872009398689223 (
  cons item10507383023716037 (
  cons item10910196884183321 (
  cons item11069929763888377 (
  cons item11611776421107857 (nil))))))))))))))))))))))
end Sieve.Rem14b0
