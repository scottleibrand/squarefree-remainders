import Extra
namespace Sieve.Check15b65
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr196657 : Nat.Prime 196657 := 
  lucas 7 [2, 2, 2, 2, 3, 17, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr23773 : Nat.Prime 23773 := 
  lucas 5 [2, 2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr713191 : Nat.Prime 713191 := 
  lucas 3 [2, 3, 5, 23773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr1666913 : Nat.Prime 1666913 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 4007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr4007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1168956100238063411 : Extra.Classified 1168956100238063411 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 196657, 713191, 1666913] ⟨pr5, pr196657, pr713191, pr1666913, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr12641 : Nat.Prime 12641 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr12697 : Nat.Prime 12697 := 
  lucas 7 [2, 2, 2, 3, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50789 : Nat.Prime 50789 := 
  lucas 2 [2, 2, 12697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr12697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr14983 : Nat.Prime 14983 := 
  lucas 3 [2, 3, 11, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19785261263 : Nat.Prime 19785261263 := 
  lucas 5 [2, 13, 14983, 50789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr14983, pr50789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39570522527 : Nat.Prime 39570522527 := 
  lucas 5 [2, 19785261263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19785261263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1168993049191519007 : Extra.Classified 1168993049191519007 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 19, 41, 12641, 39570522527] ⟨pr3, pr19, pr41, pr12641, pr39570522527, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr153059 : Nat.Prime 153059 := 
  lucas 2 [2, 103, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3782700127 : Nat.Prime 3782700127 := 
  lucas 6 [2, 3, 3, 1373, 153059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1373, pr153059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37827001271 : Nat.Prime 37827001271 := 
  lucas 11 [2, 5, 3782700127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3782700127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr167145716592152449 : Nat.Prime 167145716592152449 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 37, 311, 37827001271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr37, pr311, pr37827001271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1170020016145067159 : Extra.Classified 1170020016145067159 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7, 167145716592152449] ⟨pr7, pr167145716592152449, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr8839 : Nat.Prime 8839 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr725341 : Nat.Prime 725341 := 
  lucas 2 [2, 2, 3, 5, 7, 11, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr559963253 : Nat.Prime 559963253 := 
  lucas 2 [2, 2, 193, 725341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr193, pr725341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr148950225299 : Nat.Prime 148950225299 := 
  lucas 2 [2, 7, 19, 559963253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr559963253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1170431655820478941 : Extra.Classified 1170431655820478941 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 127, 8839, 148950225299] ⟨pr7, pr127, pr8839, pr148950225299, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr117503 : Nat.Prime 117503 := 
  lucas 5 [2, 7, 7, 11, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr11, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71481305009 : Nat.Prime 71481305009 := 
  lucas 3 [2, 2, 2, 2, 193, 197, 117503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr193, pr197, pr117503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr570992664411893 : Nat.Prime 570992664411893 := 
  lucas 2 [2, 2, 1997, 71481305009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1997, pr71481305009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1171105954708792799 : Extra.Classified 1171105954708792799 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 293, 570992664411893] ⟨pr7, pr293, pr570992664411893, trivial⟩ (by decide +kernel)⟩
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr21647 : Nat.Prime 21647 := 
  lucas 5 [2, 79, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr79, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr5574448853 : Nat.Prime 5574448853 := 
  lucas 11 [2, 2, 7, 17, 541, 21647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr541, pr21647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11148897707 : Nat.Prime 11148897707 := 
  lucas 2 [2, 5574448853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5574448853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149127655728833 : Nat.Prime 149127655728833 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 11, 19, 11148897707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr19, pr11148897707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1172590756995814391 : Extra.Classified 1172590756995814391 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 2621, 149127655728833] ⟨pr3, pr2621, pr149127655728833, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3313561 : Nat.Prime 3313561 := 
  lucas 14 [2, 2, 2, 3, 5, 53, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr53, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25411 : Nat.Prime 25411 := 
  lucas 7 [2, 3, 5, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr304933 : Nat.Prime 304933 := 
  lucas 7 [2, 2, 3, 25411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr25411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3049331 : Nat.Prime 3049331 := 
  lucas 2 [2, 5, 304933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr304933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6098663 : Nat.Prime 6098663 := 
  lucas 5 [2, 3049331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3049331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1902782857 : Nat.Prime 1902782857 := 
  lucas 5 [2, 2, 2, 3, 13, 6098663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr6098663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37829922398542663 : Nat.Prime 37829922398542663 := 
  lucas 3 [2, 3, 3313561, 1902782857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3313561, pr1902782857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1172727594354838937 : Extra.Classified 1172727594354838937 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [31, 37829922398542663] ⟨pr31, pr37829922398542663, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr2243 : Nat.Prime 2243 := by norm_num
theorem pr1153 : Nat.Prime 1153 := by norm_num
theorem pr122219 : Nat.Prime 122219 := 
  lucas 2 [2, 53, 1153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr1153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr185123 : Nat.Prime 185123 := 
  lucas 2 [2, 7, 7, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr370247 : Nat.Prime 370247 := 
  lucas 5 [2, 185123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr185123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1173626949477392239 : Extra.Classified 1173626949477392239 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [31, 373, 2243, 122219, 370247] ⟨pr31, pr373, pr2243, pr122219, pr370247, trivial⟩ (by decide +kernel)⟩
theorem pr7499 : Nat.Prime 7499 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr777389 : Nat.Prime 777389 := 
  lucas 2 [2, 2, 109, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr109, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6219113 : Nat.Prime 6219113 := 
  lucas 3 [2, 2, 2, 777389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr777389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3893164739 : Nat.Prime 3893164739 := 
  lucas 2 [2, 313, 6219113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr313, pr6219113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr20101 : Nat.Prime 20101 := 
  lucas 6 [2, 2, 3, 5, 5, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156513008837279 : Nat.Prime 156513008837279 := 
  lucas 23 [2, 20101, 3893164739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20101, pr3893164739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1173691053270755237 : Extra.Classified 1173691053270755237 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [7499, 156513008837279] ⟨pr7499, pr156513008837279, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr6534287 : Nat.Prime 6534287 := 
  lucas 5 [2, 11, 229, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr229, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr7480937 : Nat.Prime 7480937 := 
  lucas 3 [2, 2, 2, 907, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr907, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1175381861808467387 : Extra.Classified 1175381861808467387 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 7, 229, 6534287, 7480937] ⟨pr3, pr5, pr7, pr229, pr6534287, pr7480937, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr5669 : Nat.Prime 5669 := by norm_num
theorem pr238099 : Nat.Prime 238099 := 
  lucas 2 [2, 3, 7, 5669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42857821 : Nat.Prime 42857821 := 
  lucas 6 [2, 2, 3, 3, 5, 238099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr238099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50657944423 : Nat.Prime 50657944423 := 
  lucas 3 [2, 3, 197, 42857821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr197, pr42857821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25011144268190099 : Nat.Prime 25011144268190099 := 
  lucas 2 [2, 43, 5741, 50657944423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr5741, pr50657944423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1175523780604934909 : Extra.Classified 1175523780604934909 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [47, 25011144268190099] ⟨pr47, pr25011144268190099, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr12239 : Nat.Prime 12239 := 
  lucas 13 [2, 29, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5238293 : Nat.Prime 5238293 := 
  lucas 2 [2, 2, 107, 12239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr107, pr12239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197693177821 : Nat.Prime 197693177821 := 
  lucas 2 [2, 2, 3, 5, 17, 37, 5238293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr37, pr5238293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1176018395369672317 : Extra.Classified 1176018395369672317 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 349, 487, 197693177821] ⟨pr5, pr7, pr349, pr487, pr197693177821, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr63185377 : Nat.Prime 63185377 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 499, 1319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr499, pr1319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr252741509 : Nat.Prime 252741509 := 
  lucas 2 [2, 2, 63185377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr63185377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95536290403 : Nat.Prime 95536290403 := 
  lucas 2 [2, 3, 3, 3, 7, 252741509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr252741509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1176070173364985971 : Extra.Classified 1176070173364985971 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 17, 31, 47, 71, 95536290403] ⟨pr7, pr17, pr31, pr47, pr71, pr95536290403, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr37181 : Nat.Prime 37181 := 
  lucas 2 [2, 2, 5, 11, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117194513 : Nat.Prime 117194513 := 
  lucas 3 [2, 2, 2, 2, 197, 37181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr197, pr37181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10781895197 : Nat.Prime 10781895197 := 
  lucas 2 [2, 2, 23, 117194513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr117194513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54728900019973 : Nat.Prime 54728900019973 := 
  lucas 6 [2, 2, 3, 3, 3, 47, 10781895197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr47, pr10781895197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1970240400719029 : Nat.Prime 1970240400719029 := 
  lucas 6 [2, 2, 3, 3, 54728900019973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr54728900019973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1176233519229260321 : Extra.Classified 1176233519229260321 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 199, 1970240400719029] ⟨pr3, pr199, pr1970240400719029, trivial⟩ (by decide +kernel)⟩
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr145949 : Nat.Prime 145949 := 
  lucas 2 [2, 2, 11, 31, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr31, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39100028999 : Nat.Prime 39100028999 := 
  lucas 11 [2, 29, 31, 149, 145949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr149, pr145949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1061565787322851 : Nat.Prime 1061565787322851 := 
  lucas 3 [2, 3, 5, 5, 181, 39100028999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr181, pr39100028999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1177276458141043807 : Extra.Classified 1177276458141043807 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1109, 1061565787322851] ⟨pr1109, pr1061565787322851, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr8431 : Nat.Prime 8431 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr988759 : Nat.Prime 988759 := 
  lucas 3 [2, 3, 3, 163, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr163, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr392469023042329487 : Nat.Prime 392469023042329487 := 
  lucas 5 [2, 11, 29, 109, 677, 8431, 988759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr109, pr677, pr8431, pr988759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1177407069126988477 : Extra.Classified 1177407069126988477 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 392469023042329487] ⟨pr3, pr392469023042329487, trivial⟩ (by decide +kernel)⟩
theorem pr106261 : Nat.Prime 106261 := 
  lucas 2 [2, 2, 3, 5, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23857 : Nat.Prime 23857 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24572711 : Nat.Prime 24572711 := 
  lucas 7 [2, 5, 103, 23857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr103, pr23857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr527821832281 : Nat.Prime 527821832281 := 
  lucas 17 [2, 2, 2, 3, 5, 179, 24572711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr179, pr24572711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1177824390120242257 : Extra.Classified 1177824390120242257 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 106261, 527821832281] ⟨pr3, pr7, pr106261, pr527821832281, trivial⟩ (by decide +kernel)⟩
theorem pr70841 : Nat.Prime 70841 := 
  lucas 3 [2, 2, 2, 5, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50297111 : Nat.Prime 50297111 := 
  lucas 7 [2, 5, 71, 70841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr71, pr70841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100594223 : Nat.Prime 100594223 := 
  lucas 5 [2, 50297111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr50297111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr33937 : Nat.Prime 33937 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28751 : Nat.Prime 28751 := 
  lucas 14 [2, 5, 5, 5, 5, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57503 : Nat.Prime 57503 := 
  lucas 5 [2, 28751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr28751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3902958623 : Nat.Prime 3902958623 := 
  lucas 5 [2, 33937, 57503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr33937, pr57503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1177845270245505299 : Extra.Classified 1177845270245505299 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 100594223, 3902958623] ⟨pr3, pr100594223, pr3902958623, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr43801 : Nat.Prime 43801 := 
  lucas 31 [2, 2, 2, 3, 5, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr262807 : Nat.Prime 262807 := 
  lucas 3 [2, 3, 43801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr20921 : Nat.Prime 20921 := 
  lucas 3 [2, 2, 2, 5, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6025249 : Nat.Prime 6025249 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 20921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr20921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24100997 : Nat.Prime 24100997 := 
  lucas 2 [2, 2, 6025249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6025249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43526400583 : Nat.Prime 43526400583 := 
  lucas 6 [2, 3, 7, 43, 24100997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr43, pr24100997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1178221404075697559 : Extra.Classified 1178221404075697559 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [103, 262807, 43526400583] ⟨pr103, pr262807, pr43526400583, trivial⟩ (by decide +kernel)⟩
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr203417 : Nat.Prime 203417 := 
  lucas 3 [2, 2, 2, 47, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1210236427 : Nat.Prime 1210236427 := 
  lucas 3 [2, 3, 3, 7, 17, 19, 131, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr19, pr131, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1178968774405103599 : Extra.Classified 1178968774405103599 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [4789, 203417, 1210236427] ⟨pr4789, pr203417, pr1210236427, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr4021 : Nat.Prime 4021 := by norm_num
theorem pr1608401 : Nat.Prime 1608401 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 4021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr4021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12867209 : Nat.Prime 12867209 := 
  lucas 3 [2, 2, 2, 1608401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1608401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr49009 : Nat.Prime 49009 := 
  lucas 19 [2, 2, 2, 2, 3, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1502223869 : Nat.Prime 1502223869 := 
  lucas 2 [2, 2, 79, 97, 49009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr97, pr49009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1179095137719912977 : Extra.Classified 1179095137719912977 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [61, 12867209, 1502223869] ⟨pr61, pr12867209, pr1502223869, trivial⟩ (by decide +kernel)⟩
theorem pr36559 : Nat.Prime 36559 := 
  lucas 6 [2, 3, 3, 3, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6883328521 : Nat.Prime 6883328521 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 523, 36559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr523, pr36559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr90717245076959671 : Nat.Prime 90717245076959671 := 
  lucas 3 [2, 3, 5, 13, 47, 719, 6883328521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr47, pr719, pr6883328521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1179324186000492107 : Extra.Classified 1179324186000492107 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 90717245076959671] ⟨pr13, pr90717245076959671, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr3109 : Nat.Prime 3109 := by norm_num
theorem pr12437 : Nat.Prime 12437 := 
  lucas 2 [2, 2, 3109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27784259 : Nat.Prime 27784259 := 
  lucas 2 [2, 1117, 12437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1117, pr12437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr135043 : Nat.Prime 135043 := 
  lucas 2 [2, 3, 71, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr56243524625173631 : Nat.Prime 56243524625173631 := 
  lucas 7 [2, 5, 1499, 135043, 27784259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1499, pr135043, pr27784259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1181114017128646283 : Extra.Classified 1181114017128646283 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 56243524625173631] ⟨pr3, pr7, pr56243524625173631, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr14480407 : Nat.Prime 14480407 := 
  lucas 7 [2, 3, 3, 541, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr541, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr516168587923 : Nat.Prime 516168587923 := 
  lucas 2 [2, 3, 13, 457, 14480407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr457, pr14480407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3309672985762277 : Nat.Prime 3309672985762277 := 
  lucas 2 [2, 2, 7, 229, 516168587923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr229, pr516168587923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1181553255917132953 : Extra.Classified 1181553255917132953 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 17, 3309672985762277] ⟨pr3, pr7, pr17, pr3309672985762277, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1168956100238063411, 1168993049191519007, 1170020016145067159, 1170431655820478941, 1171105954708792799, 1172590756995814391, 1172727594354838937, 1173626949477392239, 1173691053270755237, 1175381861808467387, 1175523780604934909, 1176018395369672317, 1176070173364985971, 1176233519229260321, 1177276458141043807, 1177407069126988477, 1177824390120242257, 1177845270245505299, 1178221404075697559, 1178968774405103599, 1179095137719912977, 1179324186000492107, 1181114017128646283, 1181553255917132953]
theorem checked : Safe Extra.Classified entries :=
  cons item1168956100238063411 (
  cons item1168993049191519007 (
  cons item1170020016145067159 (
  cons item1170431655820478941 (
  cons item1171105954708792799 (
  cons item1172590756995814391 (
  cons item1172727594354838937 (
  cons item1173626949477392239 (
  cons item1173691053270755237 (
  cons item1175381861808467387 (
  cons item1175523780604934909 (
  cons item1176018395369672317 (
  cons item1176070173364985971 (
  cons item1176233519229260321 (
  cons item1177276458141043807 (
  cons item1177407069126988477 (
  cons item1177824390120242257 (
  cons item1177845270245505299 (
  cons item1178221404075697559 (
  cons item1178968774405103599 (
  cons item1179095137719912977 (
  cons item1179324186000492107 (
  cons item1181114017128646283 (
  cons item1181553255917132953 (nil))))))))))))))))))))))))
end Sieve.Check15b65
