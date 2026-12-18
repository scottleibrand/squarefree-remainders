import Basic
namespace Sieve.Rem14b16
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr20939 : Nat.Prime 20939 := 
  lucas 2 [2, 19, 19, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41879 : Nat.Prime 41879 := 
  lucas 13 [2, 20939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7331 : Nat.Prime 7331 := by norm_num
theorem pr87973 : Nat.Prime 87973 := 
  lucas 2 [2, 2, 3, 7331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item209637948530140337 : Certify.Good 14 209637948530140337 :=
  ⟨4, by decide, by decide, by decide, success [23, 41, 83, 727, 41879, 87973] ⟨pr23, pr41, pr83, pr727, pr41879, pr87973, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr325189 : Nat.Prime 325189 := 
  lucas 6 [2, 2, 3, 3, 3, 3011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr9859 : Nat.Prime 9859 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr88947899 : Nat.Prime 88947899 := 
  lucas 2 [2, 13, 347, 9859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr347, pr9859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item209849992268996353 : Certify.Good 14 209849992268996353 :=
  ⟨11, by decide, by decide, by decide, success [5, 1451, 325189, 88947899] ⟨pr5, pr1451, pr325189, pr88947899, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr14088817 : Nat.Prime 14088817 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 3, 3, 7, 1553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr1553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr295693 : Nat.Prime 295693 := 
  lucas 5 [2, 2, 3, 41, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15967423 : Nat.Prime 15967423 := 
  lucas 3 [2, 3, 3, 3, 295693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr295693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item209889639867816427 : Certify.Good 14 209889639867816427 :=
  ⟨10, by decide, by decide, by decide, success [3, 311, 14088817, 15967423] ⟨pr3, pr311, pr14088817, pr15967423, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1008331 : Nat.Prime 1008331 := 
  lucas 3 [2, 3, 5, 19, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr8177359 : Nat.Prime 8177359 := 
  lucas 6 [2, 3, 7, 113, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr113, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1161184979 : Nat.Prime 1161184979 := 
  lucas 2 [2, 71, 8177359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr8177359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13934219749 : Nat.Prime 13934219749 := 
  lucas 2 [2, 2, 3, 1161184979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1161184979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item210754586005935833 : Certify.Good 14 210754586005935833 :=
  ⟨11, by decide, by decide, by decide, success [3, 5, 1008331, 13934219749] ⟨pr3, pr5, pr1008331, pr13934219749, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr6553 : Nat.Prime 6553 := by norm_num
theorem pr4729 : Nat.Prime 4729 := by norm_num
theorem pr113497 : Nat.Prime 113497 := 
  lucas 5 [2, 2, 2, 3, 4729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr4729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41993891 : Nat.Prime 41993891 := 
  lucas 2 [2, 5, 37, 113497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr113497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17889397567 : Nat.Prime 17889397567 := 
  lucas 3 [2, 3, 71, 41993891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr41993891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item210895370839535377 : Certify.Good 14 210895370839535377 :=
  ⟨7, by decide, by decide, by decide, success [7, 257, 6553, 17889397567] ⟨pr7, pr257, pr6553, pr17889397567, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr61469 : Nat.Prime 61469 := 
  lucas 2 [2, 2, 11, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10102307213 : Nat.Prime 10102307213 := 
  lucas 2 [2, 2, 181, 227, 61469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr181, pr227, pr61469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr168021573566617 : Nat.Prime 168021573566617 := 
  lucas 10 [2, 2, 2, 3, 3, 3, 7, 11, 10102307213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr10102307213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30243883241991061 : Nat.Prime 30243883241991061 := 
  lucas 2 [2, 2, 3, 3, 5, 168021573566617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr168021573566617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item211707182693937683 : Certify.Good 14 211707182693937683 :=
  ⟨8, by decide, by decide, by decide, success [7, 30243883241991061] ⟨pr7, pr30243883241991061, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr132961 : Nat.Prime 132961 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142002349 : Nat.Prime 142002349 := 
  lucas 6 [2, 2, 3, 89, 132961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr132961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr1321845053934287 : Nat.Prime 1321845053934287 := 
  lucas 5 [2, 7, 337, 1973, 142002349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr337, pr1973, pr142002349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item212817053683436591 : Certify.Good 14 212817053683436591 :=
  ⟨14, by decide, by decide, by decide, success [7, 23, 1321845053934287] ⟨pr7, pr23, pr1321845053934287, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr12109 : Nat.Prime 12109 := 
  lucas 6 [2, 2, 3, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr73785225904123 : Nat.Prime 73785225904123 := 
  lucas 2 [2, 3, 37, 79, 157, 2213, 12109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr79, pr157, pr2213, pr12109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item212870376733394983 : Certify.Good 14 212870376733394983 :=
  ⟨7, by decide, by decide, by decide, success [5, 577, 73785225904123] ⟨pr5, pr577, pr73785225904123, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr1142483 : Nat.Prime 1142483 := 
  lucas 2 [2, 11, 11, 4721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr4721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr70735421 : Nat.Prime 70735421 := 
  lucas 2 [2, 2, 5, 7, 7, 89, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr89, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item212944932134553809 : Certify.Good 14 212944932134553809 :=
  ⟨2, by decide, by decide, by decide, success [5, 17, 31, 1142483, 70735421] ⟨pr5, pr17, pr31, pr1142483, pr70735421, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr376153 : Nat.Prime 376153 := 
  lucas 5 [2, 2, 2, 3, 7, 2239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr2239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr15193 : Nat.Prime 15193 := 
  lucas 5 [2, 2, 2, 3, 3, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1276213 : Nat.Prime 1276213 := 
  lucas 2 [2, 2, 3, 7, 15193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr15193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item213029986706597713 : Certify.Good 14 213029986706597713 :=
  ⟨7, by decide, by decide, by decide, success [5, 7, 31, 409, 376153, 1276213] ⟨pr5, pr7, pr31, pr409, pr376153, pr1276213, trivial⟩ (by decide +kernel)⟩
theorem pr8887 : Nat.Prime 8887 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr7057 : Nat.Prime 7057 := by norm_num
theorem pr70571 : Nat.Prime 70571 := 
  lucas 2 [2, 5, 7057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr282989711 : Nat.Prime 282989711 := 
  lucas 7 [2, 5, 401, 70571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr401, pr70571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8007476862457 : Nat.Prime 8007476862457 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 131, 282989711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr131, pr282989711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item213487340629966589 : Certify.Good 14 213487340629966589 :=
  ⟨9, by decide, by decide, by decide, success [3, 8887, 8007476862457] ⟨pr3, pr8887, pr8007476862457, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2819 : Nat.Prime 2819 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr2539 : Nat.Prime 2539 := by norm_num
theorem pr53572901 : Nat.Prime 53572901 := 
  lucas 2 [2, 2, 5, 5, 211, 2539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr211, pr2539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr321437407 : Nat.Prime 321437407 := 
  lucas 3 [2, 3, 53572901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53572901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr974998086158309 : Nat.Prime 974998086158309 := 
  lucas 2 [2, 2, 269, 2819, 321437407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr269, pr2819, pr321437407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item213524580868669687 : Certify.Good 14 213524580868669687 :=
  ⟨4, by decide, by decide, by decide, success [3, 73, 974998086158309] ⟨pr3, pr73, pr974998086158309, trivial⟩ (by decide +kernel)⟩
theorem pr5479 : Nat.Prime 5479 := by norm_num
theorem pr131497 : Nat.Prime 131497 := 
  lucas 5 [2, 2, 2, 3, 5479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr10589 : Nat.Prime 10589 := 
  lucas 2 [2, 2, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21179 : Nat.Prime 21179 := 
  lucas 2 [2, 10589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr932596087 : Nat.Prime 932596087 := 
  lucas 3 [2, 3, 41, 179, 21179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr179, pr21179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item213750343277852609 : Certify.Good 14 213750343277852609 :=
  ⟨5, by decide, by decide, by decide, success [3, 7, 83, 131497, 932596087] ⟨pr3, pr7, pr83, pr131497, pr932596087, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1445351 : Nat.Prime 1445351 := 
  lucas 13 [2, 5, 5, 137, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr137, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2890703 : Nat.Prime 2890703 := 
  lucas 5 [2, 1445351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1445351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr352665767 : Nat.Prime 352665767 := 
  lucas 5 [2, 61, 2890703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr2890703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr17791 : Nat.Prime 17791 := 
  lucas 3 [2, 3, 5, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30643567210844149 : Nat.Prime 30643567210844149 := 
  lucas 2 [2, 2, 3, 11, 37, 17791, 352665767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr37, pr17791, pr352665767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item214504970475909107 : Certify.Good 14 214504970475909107 :=
  ⟨6, by decide, by decide, by decide, success [7, 30643567210844149] ⟨pr7, pr30643567210844149, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr266099 : Nat.Prime 266099 := 
  lucas 2 [2, 7, 83, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr83, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr7828697 : Nat.Prime 7828697 := 
  lucas 3 [2, 2, 2, 47, 47, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr47, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24998501316037 : Nat.Prime 24998501316037 := 
  lucas 2 [2, 2, 3, 266099, 7828697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr266099, pr7828697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item214712127803442305 : Certify.Good 14 214712127803442305 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 409, 24998501316037] ⟨pr3, pr7, pr409, pr24998501316037, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr222841 : Nat.Prime 222841 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1726597 : Nat.Prime 1726597 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 73, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr73, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41438329 : Nat.Prime 41438329 := 
  lucas 19 [2, 2, 2, 3, 1726597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1726597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr497259949 : Nat.Prime 497259949 := 
  lucas 2 [2, 2, 3, 41438329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41438329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item214860404428216607 : Certify.Good 14 214860404428216607 :=
  ⟨8, by decide, by decide, by decide, success [7, 277, 222841, 497259949] ⟨pr7, pr277, pr222841, pr497259949, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr251767381 : Nat.Prime 251767381 := 
  lucas 11 [2, 2, 3, 5, 97, 181, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr97, pr181, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr53407 : Nat.Prime 53407 := 
  lucas 5 [2, 3, 3, 3, 23, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23712709 : Nat.Prime 23712709 := 
  lucas 2 [2, 2, 3, 37, 53407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37, pr53407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr284552509 : Nat.Prime 284552509 := 
  lucas 2 [2, 2, 3, 23712709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23712709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item214923119843727299 : Certify.Good 14 214923119843727299 :=
  ⟨9, by decide, by decide, by decide, success [3, 251767381, 284552509] ⟨pr3, pr251767381, pr284552509, trivial⟩ (by decide +kernel)⟩
theorem pr12949501 : Nat.Prime 12949501 := 
  lucas 13 [2, 2, 3, 5, 5, 5, 89, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr89, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77697007 : Nat.Prime 77697007 := 
  lucas 3 [2, 3, 12949501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12949501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr607619 : Nat.Prime 607619 := 
  lucas 2 [2, 11, 71, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr71, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr923580881 : Nat.Prime 923580881 := 
  lucas 3 [2, 2, 2, 2, 5, 19, 607619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr19, pr607619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item215278410528369533 : Certify.Good 14 215278410528369533 :=
  ⟨5, by decide, by decide, by decide, success [3, 77697007, 923580881] ⟨pr3, pr77697007, pr923580881, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr335131 : Nat.Prime 335131 := 
  lucas 2 [2, 3, 5, 11171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr455778161 : Nat.Prime 455778161 := 
  lucas 3 [2, 2, 2, 2, 5, 17, 335131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr17, pr335131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr473098009 : Nat.Prime 473098009 := 
  lucas 7 [2, 2, 2, 3, 83, 439, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr83, pr439, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item215627740514781457 : Certify.Good 14 215627740514781457 :=
  ⟨3, by decide, by decide, by decide, success [455778161, 473098009] ⟨pr455778161, pr473098009, trivial⟩ (by decide +kernel)⟩
theorem pr48619 : Nat.Prime 48619 := 
  lucas 2 [2, 3, 3, 37, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr110647 : Nat.Prime 110647 := 
  lucas 3 [2, 3, 3, 3, 3, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58066824845443 : Nat.Prime 58066824845443 := 
  lucas 5 [2, 3, 7, 257, 48619, 110647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr257, pr48619, pr110647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30891550817775677 : Nat.Prime 30891550817775677 := 
  lucas 2 [2, 2, 7, 19, 58066824845443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr58066824845443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item216240855724429741 : Certify.Good 14 216240855724429741 :=
  ⟨1, by decide, by decide, by decide, success [7, 30891550817775677] ⟨pr7, pr30891550817775677, trivial⟩ (by decide +kernel)⟩
theorem pr62603 : Nat.Prime 62603 := 
  lucas 2 [2, 113, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr57301 : Nat.Prime 57301 := 
  lucas 6 [2, 2, 3, 5, 5, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7174429007 : Nat.Prime 7174429007 := 
  lucas 5 [2, 57301, 62603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr57301, pr62603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47179045150033 : Nat.Prime 47179045150033 := 
  lucas 5 [2, 2, 2, 2, 3, 137, 7174429007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr137, pr7174429007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item216315922012917689 : Certify.Good 14 216315922012917689 :=
  ⟨14, by decide, by decide, by decide, success [5, 7, 131, 47179045150033] ⟨pr5, pr7, pr131, pr47179045150033, trivial⟩ (by decide +kernel)⟩
theorem pr5273 : Nat.Prime 5273 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr241363 : Nat.Prime 241363 := 
  lucas 2 [2, 3, 3, 11, 23, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr23, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr774775231 : Nat.Prime 774775231 := 
  lucas 3 [2, 3, 5, 107, 241363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr107, pr241363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13702674735467 : Nat.Prime 13702674735467 := 
  lucas 2 [2, 37, 239, 774775231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr239, pr774775231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item216762611640352481 : Certify.Good 14 216762611640352481 :=
  ⟨3, by decide, by decide, by decide, success [3, 5273, 13702674735467] ⟨pr3, pr5273, pr13702674735467, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [209637948530140337, 209849992268996353, 209889639867816427, 210754586005935833, 210895370839535377, 211707182693937683, 212817053683436591, 212870376733394983, 212944932134553809, 213029986706597713, 213487340629966589, 213524580868669687, 213750343277852609, 214504970475909107, 214712127803442305, 214860404428216607, 214923119843727299, 215278410528369533, 215627740514781457, 216240855724429741, 216315922012917689, 216762611640352481]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item209637948530140337 (
  cons item209849992268996353 (
  cons item209889639867816427 (
  cons item210754586005935833 (
  cons item210895370839535377 (
  cons item211707182693937683 (
  cons item212817053683436591 (
  cons item212870376733394983 (
  cons item212944932134553809 (
  cons item213029986706597713 (
  cons item213487340629966589 (
  cons item213524580868669687 (
  cons item213750343277852609 (
  cons item214504970475909107 (
  cons item214712127803442305 (
  cons item214860404428216607 (
  cons item214923119843727299 (
  cons item215278410528369533 (
  cons item215627740514781457 (
  cons item216240855724429741 (
  cons item216315922012917689 (
  cons item216762611640352481 (nil))))))))))))))))))))))
end Sieve.Rem14b16
