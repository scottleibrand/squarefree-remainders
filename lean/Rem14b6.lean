import Basic
namespace Sieve.Rem14b6
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6091 : Nat.Prime 6091 := by norm_num
theorem pr5557 : Nat.Prime 5557 := by norm_num
theorem pr3915671362979351 : Nat.Prime 3915671362979351 := 
  lucas 31 [2, 5, 5, 13, 43, 4139, 5557, 6091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr43, pr4139, pr5557, pr6091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item82229098622570467 : Certify.Good 14 82229098622570467 :=
  ⟨12, by decide, by decide, by decide, success [3, 7, 3915671362979351] ⟨pr3, pr7, pr3915671362979351, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr11251 : Nat.Prime 11251 := 
  lucas 13 [2, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2341 : Nat.Prime 2341 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr288813853 : Nat.Prime 288813853 := 
  lucas 26 [2, 2, 3, 3, 23, 149, 2341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr149, pr2341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39278684009 : Nat.Prime 39278684009 := 
  lucas 3 [2, 2, 2, 17, 288813853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr288813853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item82639876597843441 : Certify.Good 14 82639876597843441 :=
  ⟨3, by decide, by decide, by decide, success [11, 17, 11251, 39278684009] ⟨pr11, pr17, pr11251, pr39278684009, trivial⟩ (by decide +kernel)⟩
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr77713 : Nat.Prime 77713 := 
  lucas 7 [2, 2, 2, 2, 3, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29841793 : Nat.Prime 29841793 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 77713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr77713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr2380429872448519 : Nat.Prime 2380429872448519 := 
  lucas 6 [2, 3, 11, 601, 2011, 29841793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr601, pr2011, pr29841793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item83315045535698677 : Certify.Good 14 83315045535698677 :=
  ⟨9, by decide, by decide, by decide, success [5, 7, 2380429872448519] ⟨pr5, pr7, pr2380429872448519, trivial⟩ (by decide +kernel)⟩
theorem pr5153 : Nat.Prime 5153 := by norm_num
theorem pr2549 : Nat.Prime 2549 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr9311 : Nat.Prime 9311 := by norm_num
theorem pr59329693 : Nat.Prime 59329693 := 
  lucas 2 [2, 2, 3, 3, 3, 59, 9311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr59, pr9311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84163896673119469 : Nat.Prime 84163896673119469 := 
  lucas 2 [2, 2, 3, 3, 3, 2549, 5153, 59329693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr2549, pr5153, pr59329693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item84163896673119533 : Certify.Good 14 84163896673119533 :=
  ⟨6, by decide, by decide, by decide, success [84163896673119469] ⟨pr84163896673119469, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr27779 : Nat.Prime 27779 := 
  lucas 2 [2, 17, 19, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr19044019 : Nat.Prime 19044019 := 
  lucas 3 [2, 3, 3, 3, 7, 83, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr83, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76176077 : Nat.Prime 76176077 := 
  lucas 2 [2, 2, 19044019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19044019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13711693861 : Nat.Prime 13711693861 := 
  lucas 2 [2, 2, 3, 3, 5, 76176077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr76176077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item84178268772019283 : Certify.Good 14 84178268772019283 :=
  ⟨14, by decide, by decide, by decide, success [13, 17, 27779, 13711693861] ⟨pr13, pr17, pr27779, pr13711693861, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr336640321 : Nat.Prime 336640321 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 47, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr47, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1269807290813 : Nat.Prime 1269807290813 := 
  lucas 2 [2, 2, 23, 41, 336640321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr41, pr336640321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2415173467126327 : Nat.Prime 2415173467126327 := 
  lucas 5 [2, 3, 317, 1269807290813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr317, pr1269807290813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item84531071349421573 : Certify.Good 14 84531071349421573 :=
  ⟨7, by decide, by decide, by decide, success [5, 7, 2415173467126327] ⟨pr5, pr7, pr2415173467126327, trivial⟩ (by decide +kernel)⟩
theorem pr4073 : Nat.Prime 4073 := by norm_num
theorem pr24439 : Nat.Prime 24439 := 
  lucas 6 [2, 3, 4073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15836473 : Nat.Prime 15836473 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 24439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr24439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr11399 : Nat.Prime 11399 := 
  lucas 11 [2, 41, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91193 : Nat.Prime 91193 := 
  lucas 3 [2, 2, 2, 11399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45049343 : Nat.Prime 45049343 := 
  lucas 5 [2, 13, 19, 91193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr91193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item84897301786385537 : Certify.Good 14 84897301786385537 :=
  ⟨12, by decide, by decide, by decide, success [7, 17, 15836473, 45049343] ⟨pr7, pr17, pr15836473, pr45049343, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr151013 : Nat.Prime 151013 := 
  lucas 2 [2, 2, 19, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1812157 : Nat.Prime 1812157 := 
  lucas 6 [2, 2, 3, 151013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr151013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10872943 : Nat.Prime 10872943 := 
  lucas 3 [2, 3, 1812157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1812157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr913044515483 : Nat.Prime 913044515483 := 
  lucas 2 [2, 11, 11, 347, 10872943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr347, pr10872943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86254402333163591 : Certify.Good 14 86254402333163591 :=
  ⟨6, by decide, by decide, by decide, success [17, 5557, 913044515483] ⟨pr17, pr5557, pr913044515483, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr135757 : Nat.Prime 135757 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3413 : Nat.Prime 3413 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr6662177 : Nat.Prime 6662177 := 
  lucas 3 [2, 2, 2, 2, 2, 61, 3413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr61, pr3413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1092597029 : Nat.Prime 1092597029 := 
  lucas 2 [2, 2, 41, 6662177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr6662177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86475046106858791 : Certify.Good 14 86475046106858791 :=
  ⟨13, by decide, by decide, by decide, success [11, 53, 135757, 1092597029] ⟨pr11, pr53, pr135757, pr1092597029, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr295037 : Nat.Prime 295037 := 
  lucas 2 [2, 2, 7, 41, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr41, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4130519 : Nat.Prime 4130519 := 
  lucas 7 [2, 7, 295037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr295037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33044153 : Nat.Prime 33044153 := 
  lucas 3 [2, 2, 2, 4130519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4130519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr873971459 : Nat.Prime 873971459 := 
  lucas 2 [2, 251, 571, 3049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr251, pr571, pr3049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86638939826487689 : Certify.Good 14 86638939826487689 :=
  ⟨3, by decide, by decide, by decide, success [3, 33044153, 873971459] ⟨pr3, pr33044153, pr873971459, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr49121 : Nat.Prime 49121 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr392969 : Nat.Prime 392969 := 
  lucas 3 [2, 2, 2, 49121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr49121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7603 : Nat.Prime 7603 := by norm_num
theorem pr182473 : Nat.Prime 182473 := 
  lucas 5 [2, 2, 2, 3, 7603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613109281 : Nat.Prime 613109281 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 5, 7, 182473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr182473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7357311373 : Nat.Prime 7357311373 := 
  lucas 2 [2, 2, 3, 613109281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr613109281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr220719341191 : Nat.Prime 220719341191 := 
  lucas 3 [2, 3, 5, 7357311373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7357311373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86735858788488127 : Certify.Good 14 86735858788488127 :=
  ⟨11, by decide, by decide, by decide, success [392969, 220719341191] ⟨pr392969, pr220719341191, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr99971 : Nat.Prime 99971 := 
  lucas 2 [2, 5, 13, 769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5998261 : Nat.Prime 5998261 := 
  lucas 2 [2, 2, 3, 5, 99971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr99971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1007707849 : Nat.Prime 1007707849 := 
  lucas 13 [2, 2, 2, 3, 7, 5998261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr5998261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131002020371 : Nat.Prime 131002020371 := 
  lucas 6 [2, 5, 13, 1007707849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr1007707849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item87395508852125609 : Certify.Good 14 87395508852125609 :=
  ⟨3, by decide, by decide, by decide, success [3, 17, 103, 127, 131002020371] ⟨pr3, pr17, pr103, pr127, pr131002020371, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr69792617 : Nat.Prime 69792617 := 
  lucas 3 [2, 2, 2, 17, 101, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr101, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr139133675768011 : Nat.Prime 139133675768011 := 
  lucas 10 [2, 3, 5, 7, 11, 863, 69792617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr863, pr69792617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item87515082058078921 : Certify.Good 14 87515082058078921 :=
  ⟨1, by decide, by decide, by decide, success [17, 37, 139133675768011] ⟨pr17, pr37, pr139133675768011, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr15679 : Nat.Prime 15679 := 
  lucas 11 [2, 3, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9127 : Nat.Prime 9127 := by norm_num
theorem pr236691093383 : Nat.Prime 236691093383 := 
  lucas 5 [2, 827, 9127, 15679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr827, pr9127, pr15679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22722344964769 : Nat.Prime 22722344964769 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 236691093383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr236691093383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item87594639839188591 : Certify.Good 14 87594639839188591 :=
  ⟨12, by decide, by decide, by decide, success [3, 5, 257, 22722344964769] ⟨pr3, pr5, pr257, pr22722344964769, trivial⟩ (by decide +kernel)⟩
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1695887 : Nat.Prime 1695887 := 
  lucas 5 [2, 17, 31, 1609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr31, pr1609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr27524246011 : Nat.Prime 27524246011 := 
  lucas 2 [2, 3, 5, 541, 1695887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr541, pr1695887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr11174843880467 : Nat.Prime 11174843880467 := 
  lucas 2 [2, 7, 29, 27524246011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr27524246011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88247742124047907 : Certify.Good 14 88247742124047907 :=
  ⟨3, by decide, by decide, by decide, success [53, 149, 11174843880467] ⟨pr53, pr149, pr11174843880467, trivial⟩ (by decide +kernel)⟩
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr7919 : Nat.Prime 7919 := by norm_num
theorem pr3813584507 : Nat.Prime 3813584507 := 
  lucas 2 [2, 19, 19, 23, 29, 7919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr19, pr23, pr29, pr7919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88606961856550523 : Certify.Good 14 88606961856550523 :=
  ⟨12, by decide, by decide, by decide, success [7, 571, 5813, 3813584507] ⟨pr7, pr571, pr5813, pr3813584507, trivial⟩ (by decide +kernel)⟩
theorem pr8233 : Nat.Prime 8233 := by norm_num
theorem pr32933 : Nat.Prime 32933 := 
  lucas 2 [2, 2, 8233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr12263057 : Nat.Prime 12263057 := 
  lucas 3 [2, 2, 2, 2, 13, 19, 29, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr19, pr29, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr500785477664441 : Nat.Prime 500785477664441 := 
  lucas 6 [2, 2, 2, 5, 31, 32933, 12263057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr31, pr32933, pr12263057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88639029546610153 : Certify.Good 14 88639029546610153 :=
  ⟨12, by decide, by decide, by decide, success [3, 59, 500785477664441] ⟨pr3, pr59, pr500785477664441, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr7499 : Nat.Prime 7499 := by norm_num
theorem pr87063391 : Nat.Prime 87063391 := 
  lucas 3 [2, 3, 3, 3, 5, 43, 7499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr43, pr7499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr422245779855607 : Nat.Prime 422245779855607 := 
  lucas 3 [2, 3, 3, 7, 61, 631, 87063391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr61, pr631, pr87063391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item90782842668955537 : Certify.Good 14 90782842668955537 :=
  ⟨5, by decide, by decide, by decide, success [5, 43, 422245779855607] ⟨pr5, pr43, pr422245779855607, trivial⟩ (by decide +kernel)⟩
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr144497 : Nat.Prime 144497 := 
  lucas 3 [2, 2, 2, 2, 11, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1155977 : Nat.Prime 1155977 := 
  lucas 3 [2, 2, 2, 144497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr144497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr14401 : Nat.Prime 14401 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987339 : Nat.Prime 1987339 := 
  lucas 2 [2, 3, 23, 14401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr14401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78801966029 : Nat.Prime 78801966029 := 
  lucas 2 [2, 2, 23, 431, 1987339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr431, pr1987339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91093260284305337 : Certify.Good 14 91093260284305337 :=
  ⟨2, by decide, by decide, by decide, success [1155977, 78801966029] ⟨pr1155977, pr78801966029, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr2609 : Nat.Prime 2609 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr18341 : Nat.Prime 18341 := 
  lucas 3 [2, 2, 5, 7, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr330139 : Nat.Prime 330139 := 
  lucas 2 [2, 3, 3, 18341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr18341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5167995907 : Nat.Prime 5167995907 := 
  lucas 3 [2, 3, 2609, 330139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2609, pr330139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item91542339419401721 : Certify.Good 14 91542339419401721 :=
  ⟨4, by decide, by decide, by decide, success [5, 107, 113, 293, 5167995907] ⟨pr5, pr107, pr113, pr293, pr5167995907, trivial⟩ (by decide +kernel)⟩
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr705079 : Nat.Prime 705079 := 
  lucas 3 [2, 3, 3, 3, 11, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9887 : Nat.Prime 9887 := by norm_num
theorem pr8089 : Nat.Prime 8089 := by norm_num
theorem pr1119663203 : Nat.Prime 1119663203 := 
  lucas 2 [2, 7, 8089, 9887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr8089, pr9887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item93944670369460499 : Certify.Good 14 93944670369460499 :=
  ⟨12, by decide, by decide, by decide, success [7, 17, 705079, 1119663203] ⟨pr7, pr17, pr705079, pr1119663203, trivial⟩ (by decide +kernel)⟩
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr13587887 : Nat.Prime 13587887 := 
  lucas 5 [2, 13, 151, 3461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr151, pr3461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr231059377 : Nat.Prime 231059377 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 17, 37, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr17, pr37, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2310593771 : Nat.Prime 2310593771 := 
  lucas 2 [2, 5, 231059377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr231059377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94188261189759727 : Certify.Good 14 94188261189759727 :=
  ⟨12, by decide, by decide, by decide, success [3, 13587887, 2310593771] ⟨pr3, pr13587887, pr2310593771, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [82229098622570467, 82639876597843441, 83315045535698677, 84163896673119533, 84178268772019283, 84531071349421573, 84897301786385537, 86254402333163591, 86475046106858791, 86638939826487689, 86735858788488127, 87395508852125609, 87515082058078921, 87594639839188591, 88247742124047907, 88606961856550523, 88639029546610153, 90782842668955537, 91093260284305337, 91542339419401721, 93944670369460499, 94188261189759727]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item82229098622570467 (
  cons item82639876597843441 (
  cons item83315045535698677 (
  cons item84163896673119533 (
  cons item84178268772019283 (
  cons item84531071349421573 (
  cons item84897301786385537 (
  cons item86254402333163591 (
  cons item86475046106858791 (
  cons item86638939826487689 (
  cons item86735858788488127 (
  cons item87395508852125609 (
  cons item87515082058078921 (
  cons item87594639839188591 (
  cons item88247742124047907 (
  cons item88606961856550523 (
  cons item88639029546610153 (
  cons item90782842668955537 (
  cons item91093260284305337 (
  cons item91542339419401721 (
  cons item93944670369460499 (
  cons item94188261189759727 (nil))))))))))))))))))))))
end Sieve.Rem14b6
