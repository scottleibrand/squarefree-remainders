import Basic
namespace Sieve.Rem14b5
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr3336358211 : Nat.Prime 3336358211 := 
  lucas 2 [2, 5, 241, 523, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr241, pr523, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr146953233761707 : Nat.Prime 146953233761707 := 
  lucas 2 [2, 3, 3, 2447, 3336358211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2447, pr3336358211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item68039347231670357 : Certify.Good 14 68039347231670357 :=
  ⟨4, by decide, by decide, by decide, success [463, 146953233761707] ⟨pr463, pr146953233761707, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr101089 : Nat.Prime 101089 := 
  lucas 31 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr17291 : Nat.Prime 17291 := 
  lucas 6 [2, 5, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr677103041317 : Nat.Prime 677103041317 := 
  lucas 5 [2, 2, 3, 13, 283, 887, 17291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr283, pr887, pr17291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item68447669343694229 : Certify.Good 14 68447669343694229 :=
  ⟨4, by decide, by decide, by decide, success [101089, 677103041317] ⟨pr101089, pr677103041317, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr18973 : Nat.Prime 18973 := 
  lucas 2 [2, 2, 3, 3, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr56539541 : Nat.Prime 56539541 := 
  lucas 3 [2, 2, 5, 149, 18973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr149, pr18973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr72661361 : Nat.Prime 72661361 := 
  lucas 3 [2, 2, 2, 2, 5, 911, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr911, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item69840079989380149 : Certify.Good 14 69840079989380149 :=
  ⟨5, by decide, by decide, by decide, success [17, 56539541, 72661361] ⟨pr17, pr56539541, pr72661361, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr64577 : Nat.Prime 64577 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr21589 : Nat.Prime 21589 := 
  lucas 2 [2, 2, 3, 7, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86357 : Nat.Prime 86357 := 
  lucas 2 [2, 2, 21589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55766759891 : Nat.Prime 55766759891 := 
  lucas 2 [2, 5, 64577, 86357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr64577, pr86357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item69955886977387391 : Certify.Good 14 69955886977387391 :=
  ⟨10, by decide, by decide, by decide, success [19, 103, 641, 55766759891] ⟨pr19, pr103, pr641, pr55766759891, trivial⟩ (by decide +kernel)⟩
theorem pr4877 : Nat.Prime 4877 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr10313 : Nat.Prime 10313 := 
  lucas 3 [2, 2, 2, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr17257 : Nat.Prime 17257 := 
  lucas 5 [2, 2, 2, 3, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr82051 : Nat.Prime 82051 := 
  lucas 2 [2, 3, 5, 5, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71217537158679671 : Certify.Good 14 71217537158679671 :=
  ⟨6, by decide, by decide, by decide, success [4877, 10313, 17257, 82051] ⟨pr4877, pr10313, pr17257, pr82051, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr18191 : Nat.Prime 18191 := 
  lucas 29 [2, 5, 17, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr9579671 : Nat.Prime 9579671 := 
  lucas 29 [2, 5, 17, 37, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr37, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item71427418624385849 : Certify.Good 14 71427418624385849 :=
  ⟨3, by decide, by decide, by decide, success [3, 317, 431, 18191, 9579671] ⟨pr3, pr317, pr431, pr18191, pr9579671, trivial⟩ (by decide +kernel)⟩
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr2759819 : Nat.Prime 2759819 := 
  lucas 2 [2, 967, 1427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr967, pr1427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr282088889 : Nat.Prime 282088889 := 
  lucas 3 [2, 2, 2, 17, 37, 61, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr37, pr61, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72401827626251527 : Certify.Good 14 72401827626251527 :=
  ⟨6, by decide, by decide, by decide, success [3, 31, 2759819, 282088889] ⟨pr3, pr31, pr2759819, pr282088889, trivial⟩ (by decide +kernel)⟩
theorem pr5059 : Nat.Prime 5059 := by norm_num
theorem pr50591 : Nat.Prime 50591 := 
  lucas 7 [2, 5, 5059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr207497 : Nat.Prime 207497 := 
  lucas 3 [2, 2, 2, 37, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr329101 : Nat.Prime 329101 := 
  lucas 6 [2, 2, 3, 5, 5, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item72549359499465479 : Certify.Good 14 72549359499465479 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 50591, 207497, 329101] ⟨pr3, pr7, pr50591, pr207497, pr329101, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr22531 : Nat.Prime 22531 := 
  lucas 2 [2, 3, 5, 751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr43283 : Nat.Prime 43283 := 
  lucas 2 [2, 17, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1125359 : Nat.Prime 1125359 := 
  lucas 7 [2, 13, 43283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr43283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50710927259 : Nat.Prime 50710927259 := 
  lucas 2 [2, 22531, 1125359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22531, pr1125359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item73155228687342589 : Certify.Good 14 73155228687342589 :=
  ⟨1, by decide, by decide, by decide, success [37, 127, 307, 50710927259] ⟨pr37, pr127, pr307, pr50710927259, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19751 : Nat.Prime 19751 := 
  lucas 7 [2, 5, 5, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr355519 : Nat.Prime 355519 := 
  lucas 3 [2, 3, 3, 19751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr24281 : Nat.Prime 24281 := 
  lucas 3 [2, 2, 2, 5, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71443 : Nat.Prime 71443 := 
  lucas 11 [2, 3, 3, 3, 3, 3, 3, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr285773 : Nat.Prime 285773 := 
  lucas 2 [2, 2, 71443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41633125279 : Nat.Prime 41633125279 := 
  lucas 3 [2, 3, 24281, 285773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr24281, pr285773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item74006835330326053 : Certify.Good 14 74006835330326053 :=
  ⟨11, by decide, by decide, by decide, success [5, 355519, 41633125279] ⟨pr5, pr355519, pr41633125279, trivial⟩ (by decide +kernel)⟩
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr92801 : Nat.Prime 92801 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr35245207 : Nat.Prime 35245207 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 47, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr47, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item74067049849112707 : Certify.Good 14 74067049849112707 :=
  ⟨13, by decide, by decide, by decide, success [5, 7, 647, 92801, 35245207] ⟨pr5, pr7, pr647, pr92801, pr35245207, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr187091 : Nat.Prime 187091 := 
  lucas 2 [2, 5, 53, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr4079 : Nat.Prime 4079 := by norm_num
theorem pr32403577 : Nat.Prime 32403577 := 
  lucas 5 [2, 2, 2, 3, 331, 4079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr331, pr4079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr13415080879 : Nat.Prime 13415080879 := 
  lucas 3 [2, 3, 3, 23, 32403577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr32403577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134150808791 : Nat.Prime 134150808791 := 
  lucas 73 [2, 5, 13415080879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13415080879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item75295226902555039 : Certify.Good 14 75295226902555039 :=
  ⟨12, by decide, by decide, by decide, success [3, 187091, 134150808791] ⟨pr3, pr187091, pr134150808791, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr33161 : Nat.Prime 33161 := 
  lucas 3 [2, 2, 2, 5, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1718950963 : Nat.Prime 1718950963 := 
  lucas 3 [2, 3, 179, 571, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr179, pr571, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item76667868729037867 : Certify.Good 14 76667868729037867 :=
  ⟨5, by decide, by decide, by decide, success [5, 269, 33161, 1718950963] ⟨pr5, pr269, pr33161, pr1718950963, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr25969 : Nat.Prime 25969 := 
  lucas 7 [2, 2, 2, 2, 3, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr259691 : Nat.Prime 259691 := 
  lucas 2 [2, 5, 25969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr25969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31682303 : Nat.Prime 31682303 := 
  lucas 5 [2, 61, 259691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr259691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2724678059 : Nat.Prime 2724678059 := 
  lucas 2 [2, 43, 31682303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr31682303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr136233902951 : Nat.Prime 136233902951 := 
  lucas 22 [2, 5, 5, 2724678059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr2724678059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr817403417707 : Nat.Prime 817403417707 := 
  lucas 2 [2, 3, 136233902951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr136233902951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr15478351117699753 : Nat.Prime 15478351117699753 := 
  lucas 5 [2, 2, 2, 3, 3, 263, 817403417707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr263, pr817403417707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item77391755588499277 : Certify.Good 14 77391755588499277 :=
  ⟨9, by decide, by decide, by decide, success [5, 15478351117699753] ⟨pr5, pr15478351117699753, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10303 : Nat.Prime 10303 := 
  lucas 3 [2, 3, 17, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr11197 : Nat.Prime 11197 := 
  lucas 2 [2, 2, 3, 3, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46893037 : Nat.Prime 46893037 := 
  lucas 2 [2, 2, 3, 349, 11197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr349, pr11197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1313005037 : Nat.Prime 1313005037 := 
  lucas 2 [2, 2, 7, 46893037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr46893037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49894191407 : Nat.Prime 49894191407 := 
  lucas 5 [2, 19, 1313005037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1313005037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item77623037964014503 : Certify.Good 14 77623037964014503 :=
  ⟨5, by decide, by decide, by decide, success [151, 10303, 49894191407] ⟨pr151, pr10303, pr49894191407, trivial⟩ (by decide +kernel)⟩
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr1717379 : Nat.Prime 1717379 := 
  lucas 2 [2, 13, 13, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3434759 : Nat.Prime 3434759 := 
  lucas 11 [2, 1717379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1717379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr3957233868700339 : Nat.Prime 3957233868700339 := 
  lucas 10 [2, 3, 19, 2753, 3671, 3434759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr2753, pr3671, pr3434759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15828935474801357 : Nat.Prime 15828935474801357 := 
  lucas 2 [2, 2, 3957233868700339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3957233868700339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item79144677374007809 : Certify.Good 14 79144677374007809 :=
  ⟨10, by decide, by decide, by decide, success [5, 15828935474801357] ⟨pr5, pr15828935474801357, trivial⟩ (by decide +kernel)⟩
theorem pr410833 : Nat.Prime 410833 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 3, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4929997 : Nat.Prime 4929997 := 
  lucas 5 [2, 2, 3, 410833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr410833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr134638739 : Nat.Prime 134638739 := 
  lucas 2 [2, 13, 47, 239, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr47, pr239, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3231329737 : Nat.Prime 3231329737 := 
  lucas 5 [2, 2, 2, 3, 134638739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr134638739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item79652229547103977 : Certify.Good 14 79652229547103977 :=
  ⟨5, by decide, by decide, by decide, success [5, 4929997, 3231329737] ⟨pr5, pr4929997, pr3231329737, trivial⟩ (by decide +kernel)⟩
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr3948187 : Nat.Prime 3948187 := 
  lucas 2 [2, 3, 11, 163, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr163, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr7117501 : Nat.Prime 7117501 := 
  lucas 6 [2, 2, 3, 5, 5, 5, 5, 13, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr13, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item79891782449521333 : Certify.Good 14 79891782449521333 :=
  ⟨13, by decide, by decide, by decide, success [2843, 3948187, 7117501] ⟨pr2843, pr3948187, pr7117501, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr84589 : Nat.Prime 84589 := 
  lucas 2 [2, 2, 3, 7, 19, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr19, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6936299 : Nat.Prime 6936299 := 
  lucas 2 [2, 41, 84589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr84589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4951060863211 : Nat.Prime 4951060863211 := 
  lucas 3 [2, 3, 3, 5, 7, 11, 103, 6936299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr103, pr6936299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr950603685736513 : Nat.Prime 950603685736513 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 4951060863211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr4951060863211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80801313287603609 : Certify.Good 14 80801313287603609 :=
  ⟨2, by decide, by decide, by decide, success [5, 17, 950603685736513] ⟨pr5, pr17, pr950603685736513, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr1435559 : Nat.Prime 1435559 := 
  lucas 11 [2, 29, 53, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr53, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34453417 : Nat.Prime 34453417 := 
  lucas 5 [2, 2, 2, 3, 1435559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1435559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6323 : Nat.Prime 6323 := by norm_num
theorem pr60126311770717 : Nat.Prime 60126311770717 := 
  lucas 7 [2, 2, 3, 23, 6323, 34453417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr6323, pr34453417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item80990141955156823 : Certify.Good 14 80990141955156823 :=
  ⟨10, by decide, by decide, by decide, success [3, 449, 60126311770717] ⟨pr3, pr449, pr60126311770717, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr15679 : Nat.Prime 15679 := 
  lucas 11 [2, 3, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39040711 : Nat.Prime 39040711 := 
  lucas 3 [2, 3, 5, 83, 15679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr83, pr15679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr3769 : Nat.Prime 3769 := by norm_num
theorem pr10194166786503521 : Nat.Prime 10194166786503521 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 433, 3769, 39040711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr433, pr3769, pr39040711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81553334292028169 : Nat.Prime 81553334292028169 := 
  lucas 3 [2, 2, 2, 10194166786503521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10194166786503521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81553334292030217 : Certify.Good 14 81553334292030217 :=
  ⟨11, by decide, by decide, by decide, success [81553334292028169] ⟨pr81553334292028169, trivial⟩ (by decide +kernel)⟩
theorem pr61057 : Nat.Prime 61057 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47624461 : Nat.Prime 47624461 := 
  lucas 10 [2, 2, 3, 5, 13, 61057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr61057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr40965689 : Nat.Prime 40965689 := 
  lucas 3 [2, 2, 2, 109, 109, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr109, pr109, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81931379 : Nat.Prime 81931379 := 
  lucas 2 [2, 40965689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40965689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item81940693041097123 : Certify.Good 14 81940693041097123 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 47624461, 81931379] ⟨pr3, pr7, pr47624461, pr81931379, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [68039347231670357, 68447669343694229, 69840079989380149, 69955886977387391, 71217537158679671, 71427418624385849, 72401827626251527, 72549359499465479, 73155228687342589, 74006835330326053, 74067049849112707, 75295226902555039, 76667868729037867, 77391755588499277, 77623037964014503, 79144677374007809, 79652229547103977, 79891782449521333, 80801313287603609, 80990141955156823, 81553334292030217, 81940693041097123]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item68039347231670357 (
  cons item68447669343694229 (
  cons item69840079989380149 (
  cons item69955886977387391 (
  cons item71217537158679671 (
  cons item71427418624385849 (
  cons item72401827626251527 (
  cons item72549359499465479 (
  cons item73155228687342589 (
  cons item74006835330326053 (
  cons item74067049849112707 (
  cons item75295226902555039 (
  cons item76667868729037867 (
  cons item77391755588499277 (
  cons item77623037964014503 (
  cons item79144677374007809 (
  cons item79652229547103977 (
  cons item79891782449521333 (
  cons item80801313287603609 (
  cons item80990141955156823 (
  cons item81553334292030217 (
  cons item81940693041097123 (nil))))))))))))))))))))))
end Sieve.Rem14b5
