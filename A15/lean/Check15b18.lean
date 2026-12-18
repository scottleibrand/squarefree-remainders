import Extra
namespace Sieve.Check15b18
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr64577 : Nat.Prime 64577 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr4535437 : Nat.Prime 4535437 := 
  lucas 2 [2, 2, 3, 151, 2503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr151, pr2503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30886325971 : Nat.Prime 30886325971 := 
  lucas 2 [2, 3, 5, 227, 4535437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr227, pr4535437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr185317955827 : Nat.Prime 185317955827 := 
  lucas 5 [2, 3, 30886325971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr30886325971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item466723827704169029 : Extra.Classified 466723827704169029 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 13, 64577, 185317955827] ⟨pr3, pr13, pr64577, pr185317955827, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr69073 : Nat.Prime 69073 := 
  lucas 10 [2, 2, 2, 2, 3, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr17569 : Nat.Prime 17569 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr913589 : Nat.Prime 913589 := 
  lucas 2 [2, 2, 13, 17569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item467087860628857687 : Extra.Classified 467087860628857687 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 73, 2897, 69073, 913589] ⟨pr5, pr7, pr73, pr2897, pr69073, pr913589, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr21649 : Nat.Prime 21649 := 
  lucas 14 [2, 2, 2, 2, 3, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr33931 : Nat.Prime 33931 := 
  lucas 2 [2, 3, 3, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr51521 : Nat.Prime 51521 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103043 : Nat.Prime 103043 := 
  lucas 2 [2, 51521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr51521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212680753 : Nat.Prime 212680753 := 
  lucas 7 [2, 2, 2, 2, 3, 43, 103043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr43, pr103043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item468688118009402729 : Extra.Classified 468688118009402729 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 21649, 33931, 212680753] ⟨pr3, pr21649, pr33931, pr212680753, trivial⟩ (by decide +kernel)⟩
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr6273821 : Nat.Prime 6273821 := 
  lucas 2 [2, 2, 5, 7, 41, 1093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr41, pr1093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75149245821547 : Nat.Prime 75149245821547 := 
  lucas 2 [2, 3, 3, 3, 13, 113, 151, 6273821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr113, pr151, pr6273821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item470509428088706791 : Extra.Classified 470509428088706791 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 2087, 75149245821547] ⟨pr3, pr2087, pr75149245821547, trivial⟩ (by decide +kernel)⟩
theorem pr8089 : Nat.Prime 8089 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr84190313 : Nat.Prime 84190313 := 
  lucas 3 [2, 2, 2, 1301, 8089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1301, pr8089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr63419 : Nat.Prime 63419 := 
  lucas 2 [2, 37, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr126839 : Nat.Prime 126839 := 
  lucas 11 [2, 63419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr63419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253679 : Nat.Prime 253679 := 
  lucas 17 [2, 126839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr126839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27397333 : Nat.Prime 27397333 := 
  lucas 5 [2, 2, 3, 3, 3, 253679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr253679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5589055933 : Nat.Prime 5589055933 := 
  lucas 5 [2, 2, 3, 17, 27397333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr27397333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item470544368373777541 : Extra.Classified 470544368373777541 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [84190313, 5589055933] ⟨pr84190313, pr5589055933, trivial⟩ (by decide +kernel)⟩
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr12193583 : Nat.Prime 12193583 := 
  lucas 5 [2, 2131, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2131, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr5563 : Nat.Prime 5563 := by norm_num
theorem pr38635124009 : Nat.Prime 38635124009 := 
  lucas 6 [2, 2, 2, 13, 43, 1553, 5563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr43, pr1553, pr5563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item471100591319050631 : Extra.Classified 471100591319050631 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [12193583, 38635124009] ⟨pr12193583, pr38635124009, trivial⟩ (by decide +kernel)⟩
theorem pr4421 : Nat.Prime 4421 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr963779 : Nat.Prime 963779 := 
  lucas 2 [2, 109, 4421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr4421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2777 : Nat.Prime 2777 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr97782485459 : Nat.Prime 97782485459 := 
  lucas 2 [2, 7, 47, 59, 907, 2777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr47, pr59, pr907, pr2777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item471203530265949853 : Extra.Classified 471203530265949853 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 963779, 97782485459] ⟨pr5, pr963779, pr97782485459, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr15937 : Nat.Prime 15937 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1179947 : Nat.Prime 1179947 := 
  lucas 2 [2, 23, 113, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr113, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51917669 : Nat.Prime 51917669 := 
  lucas 2 [2, 2, 11, 1179947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1179947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140800718329 : Nat.Prime 140800718329 := 
  lucas 7 [2, 2, 2, 3, 113, 51917669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr113, pr51917669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22439410480092731 : Nat.Prime 22439410480092731 := 
  lucas 2 [2, 5, 15937, 140800718329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15937, pr140800718329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item471227620081949399 : Extra.Classified 471227620081949399 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 22439410480092731] ⟨pr3, pr7, pr22439410480092731, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr96847477 : Nat.Prime 96847477 := 
  lucas 5 [2, 2, 3, 11, 173, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr173, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr387389909 : Nat.Prime 387389909 := 
  lucas 2 [2, 2, 96847477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr96847477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr749347 : Nat.Prime 749347 := 
  lucas 3 [2, 3, 13, 13, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43462127 : Nat.Prime 43462127 := 
  lucas 5 [2, 29, 749347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr749347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67347157693905773 : Nat.Prime 67347157693905773 := 
  lucas 2 [2, 2, 43462127, 387389909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43462127, pr387389909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item471430103857340539 : Extra.Classified 471430103857340539 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 67347157693905773] ⟨pr7, pr67347157693905773, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr4204283 : Nat.Prime 4204283 := 
  lucas 2 [2, 19, 31, 43, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr43, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32726138873 : Nat.Prime 32726138873 := 
  lucas 3 [2, 2, 2, 7, 139, 4204283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr139, pr4204283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr3442920713995093 : Nat.Prime 3442920713995093 := 
  lucas 14 [2, 2, 3, 11, 797, 32726138873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr797, pr32726138873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item471680137817327749 : Extra.Classified 471680137817327749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [137, 3442920713995093] ⟨pr137, pr3442920713995093, trivial⟩ (by decide +kernel)⟩
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr16981 : Nat.Prime 16981 := 
  lucas 2 [2, 2, 3, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr4244083 : Nat.Prime 4244083 := 
  lucas 2 [2, 3, 331, 2137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr331, pr2137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item472436250064783321 : Extra.Classified 472436250064783321 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 17, 31, 1777, 16981, 4244083] ⟨pr7, pr17, pr31, pr1777, pr16981, pr4244083, trivial⟩ (by decide +kernel)⟩
theorem pr2287 : Nat.Prime 2287 := by norm_num
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr26693 : Nat.Prime 26693 := 
  lucas 2 [2, 2, 6673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr12953 : Nat.Prime 12953 := 
  lucas 3 [2, 2, 2, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77719 : Nat.Prime 77719 := 
  lucas 6 [2, 3, 12953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr777191 : Nat.Prime 777191 := 
  lucas 7 [2, 5, 77719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr77719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1554383 : Nat.Prime 1554383 := 
  lucas 5 [2, 777191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr777191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2583384547 : Nat.Prime 2583384547 := 
  lucas 2 [2, 3, 277, 1554383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr277, pr1554383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item473122784555382179 : Extra.Classified 473122784555382179 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 2287, 26693, 2583384547] ⟨pr3, pr2287, pr26693, pr2583384547, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr21341 : Nat.Prime 21341 := 
  lucas 2 [2, 2, 5, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr7907 : Nat.Prime 7907 := by norm_num
theorem pr95240811283 : Nat.Prime 95240811283 := 
  lucas 13 [2, 3, 19, 19, 67, 83, 7907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr19, pr67, pr83, pr7907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item473580457786588223 : Extra.Classified 473580457786588223 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [233, 21341, 95240811283] ⟨pr233, pr21341, pr95240811283, trivial⟩ (by decide +kernel)⟩
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr245457727 : Nat.Prime 245457727 := 
  lucas 6 [2, 3, 83, 127, 3881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr127, pr3881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16200209983 : Nat.Prime 16200209983 := 
  lucas 6 [2, 3, 11, 245457727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr245457727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr388805039593 : Nat.Prime 388805039593 := 
  lucas 5 [2, 2, 2, 3, 16200209983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr16200209983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31882013246627 : Nat.Prime 31882013246627 := 
  lucas 2 [2, 41, 388805039593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr388805039593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191292079479763 : Nat.Prime 191292079479763 := 
  lucas 2 [2, 3, 31882013246627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31882013246627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item473830480871374999 : Extra.Classified 473830480871374999 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2477, 191292079479763] ⟨pr2477, pr191292079479763, trivial⟩ (by decide +kernel)⟩
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr1700659 : Nat.Prime 1700659 := 
  lucas 7 [2, 3, 3, 107, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr107, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr164581 : Nat.Prime 164581 := 
  lucas 10 [2, 2, 3, 5, 13, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr210992843 : Nat.Prime 210992843 := 
  lucas 2 [2, 641, 164581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr641, pr164581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item474010305023652889 : Extra.Classified 474010305023652889 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1321, 1700659, 210992843] ⟨pr1321, pr1700659, pr210992843, trivial⟩ (by decide +kernel)⟩
theorem pr80669 : Nat.Prime 80669 := 
  lucas 2 [2, 2, 7, 43, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr43, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89542591 : Nat.Prime 89542591 := 
  lucas 15 [2, 3, 5, 37, 80669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr37, pr80669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr537255547 : Nat.Prime 537255547 := 
  lucas 2 [2, 3, 89542591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89542591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr1325567 : Nat.Prime 1325567 := 
  lucas 5 [2, 11, 89, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr89, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr882827623 : Nat.Prime 882827623 := 
  lucas 3 [2, 3, 3, 37, 1325567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr1325567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item474304037501575037 : Extra.Classified 474304037501575037 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [537255547, 882827623] ⟨pr537255547, pr882827623, trivial⟩ (by decide +kernel)⟩
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr25541 : Nat.Prime 25541 := 
  lucas 2 [2, 2, 5, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204329 : Nat.Prime 204329 := 
  lucas 3 [2, 2, 2, 25541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr25541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr443869 : Nat.Prime 443869 := 
  lucas 2 [2, 2, 3, 47, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21143 : Nat.Prime 21143 := 
  lucas 10 [2, 11, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75077778137 : Nat.Prime 75077778137 := 
  lucas 3 [2, 2, 2, 21143, 443869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr21143, pr443869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item475557587197608287 : Extra.Classified 475557587197608287 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 204329, 75077778137] ⟨pr31, pr204329, pr75077778137, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr4663 : Nat.Prime 4663 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr1843421 : Nat.Prime 1843421 := 
  lucas 2 [2, 2, 5, 61, 1511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr61, pr1511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75963692569 : Nat.Prime 75963692569 := 
  lucas 11 [2, 2, 2, 3, 17, 101, 1843421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr101, pr1843421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item475715712017338753 : Extra.Classified 475715712017338753 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 79, 4663, 75963692569] ⟨pr17, pr79, pr4663, pr75963692569, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr11909 : Nat.Prime 11909 := 
  lucas 2 [2, 2, 13, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23819 : Nat.Prime 23819 := 
  lucas 2 [2, 11909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5478371 : Nat.Prime 5478371 := 
  lucas 10 [2, 5, 23, 23819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr23819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5273 : Nat.Prime 5273 := by norm_num
theorem pr183922241 : Nat.Prime 183922241 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 109, 5273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr109, pr5273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367844483 : Nat.Prime 367844483 := 
  lucas 2 [2, 183922241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr183922241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item477599685917994749 : Extra.Classified 477599685917994749 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 79, 5478371, 367844483] ⟨pr3, pr79, pr5478371, pr367844483, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr77929 : Nat.Prime 77929 := 
  lucas 14 [2, 2, 2, 3, 17, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2649587 : Nat.Prime 2649587 := 
  lucas 2 [2, 17, 77929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr77929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr22849633 : Nat.Prime 22849633 := 
  lucas 15 [2, 2, 2, 2, 2, 3, 3, 13, 17, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr17, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91398533 : Nat.Prime 91398533 := 
  lucas 2 [2, 2, 22849633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr22849633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr548391199 : Nat.Prime 548391199 := 
  lucas 6 [2, 3, 91398533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr91398533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item478040353097207573 : Extra.Classified 478040353097207573 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 47, 2649587, 548391199] ⟨pr7, pr47, pr2649587, pr548391199, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr413849 : Nat.Prime 413849 := 
  lucas 3 [2, 2, 2, 17, 17, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr17, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3310793 : Nat.Prime 3310793 := 
  lucas 3 [2, 2, 2, 413849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr413849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47717 : Nat.Prime 47717 := 
  lucas 2 [2, 2, 79, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6011 : Nat.Prime 6011 := by norm_num
theorem pr6883845289 : Nat.Prime 6883845289 := 
  lucas 17 [2, 2, 2, 3, 6011, 47717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr6011, pr47717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item478610722713988741 : Extra.Classified 478610722713988741 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 3310793, 6883845289] ⟨pr3, pr7, pr3310793, pr6883845289, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr160711 : Nat.Prime 160711 := 
  lucas 11 [2, 3, 5, 11, 487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr530346301 : Nat.Prime 530346301 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 160711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr160711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr50139889 : Nat.Prime 50139889 := 
  lucas 11 [2, 2, 2, 2, 3, 617, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr617, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr902518003 : Nat.Prime 902518003 := 
  lucas 2 [2, 3, 3, 50139889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr50139889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item478647084476957159 : Extra.Classified 478647084476957159 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [530346301, 902518003] ⟨pr530346301, pr902518003, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr62182111 : Nat.Prime 62182111 := 
  lucas 3 [2, 3, 5, 23, 227, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr227, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5596389991 : Nat.Prime 5596389991 := 
  lucas 11 [2, 3, 3, 5, 62182111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr62182111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13699962697969 : Nat.Prime 13699962697969 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 17, 5596389991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr17, pr5596389991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item479347994839237357 : Extra.Classified 479347994839237357 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 107, 109, 13699962697969] ⟨pr3, pr107, pr109, pr13699962697969, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr477671 : Nat.Prime 477671 := 
  lucas 17 [2, 5, 37, 1291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr1291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5987 : Nat.Prime 5987 := by norm_num
theorem pr37155323 : Nat.Prime 37155323 := 
  lucas 2 [2, 29, 107, 5987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr107, pr5987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item480669633588087841 : Extra.Classified 480669633588087841 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 53, 73, 477671, 37155323] ⟨pr7, pr53, pr73, pr477671, pr37155323, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [466723827704169029, 467087860628857687, 468688118009402729, 470509428088706791, 470544368373777541, 471100591319050631, 471203530265949853, 471227620081949399, 471430103857340539, 471680137817327749, 472436250064783321, 473122784555382179, 473580457786588223, 473830480871374999, 474010305023652889, 474304037501575037, 475557587197608287, 475715712017338753, 477599685917994749, 478040353097207573, 478610722713988741, 478647084476957159, 479347994839237357, 480669633588087841]
theorem checked : Safe Extra.Classified entries :=
  cons item466723827704169029 (
  cons item467087860628857687 (
  cons item468688118009402729 (
  cons item470509428088706791 (
  cons item470544368373777541 (
  cons item471100591319050631 (
  cons item471203530265949853 (
  cons item471227620081949399 (
  cons item471430103857340539 (
  cons item471680137817327749 (
  cons item472436250064783321 (
  cons item473122784555382179 (
  cons item473580457786588223 (
  cons item473830480871374999 (
  cons item474010305023652889 (
  cons item474304037501575037 (
  cons item475557587197608287 (
  cons item475715712017338753 (
  cons item477599685917994749 (
  cons item478040353097207573 (
  cons item478610722713988741 (
  cons item478647084476957159 (
  cons item479347994839237357 (
  cons item480669633588087841 (nil))))))))))))))))))))))))
end Sieve.Check15b18
