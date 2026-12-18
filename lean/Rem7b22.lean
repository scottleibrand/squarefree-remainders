import Basic
namespace Sieve.Rem7b22
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item67444608256457983 : PrimeCert.Good 11 67444608256457983 :=
  composite 41 (by decide +kernel)
theorem item67447749611357287 : PrimeCert.Good 11 67447749611357287 :=
  composite 2887 (by decide +kernel)
theorem item67558762677660703 : PrimeCert.Good 11 67558762677660703 :=
  composite 751 (by decide +kernel)
theorem item67600258329537187 : PrimeCert.Good 11 67600258329537187 :=
  composite 3889 (by decide +kernel)
theorem item67622689314306403 : PrimeCert.Good 11 67622689314306403 :=
  composite 131 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr46853 : Nat.Prime 46853 := 
  lucas 2 [2, 2, 13, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr33403 : Nat.Prime 33403 := 
  lucas 3 [2, 3, 19, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9660465366079301 : Nat.Prime 9660465366079301 := 
  lucas 3 [2, 2, 5, 5, 17, 3631, 33403, 46853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17, pr3631, pr33403, pr46853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67623257562555139 : PrimeCert.Good 11 67623257562555139 :=
  fun _ => ⟨5, by decide, by decide, success [7, 9660465366079301] ⟨pr7, pr9660465366079301, trivial⟩ (by decide +kernel)⟩
theorem item67629319565924239 : PrimeCert.Good 11 67629319565924239 :=
  composite 1021531783 (by decide +kernel)
theorem item67636776734172403 : PrimeCert.Good 11 67636776734172403 :=
  composite 89 (by decide +kernel)
theorem item67671804899665339 : PrimeCert.Good 11 67671804899665339 :=
  composite 17 (by decide +kernel)
theorem item67720990486440103 : PrimeCert.Good 11 67720990486440103 :=
  composite 73 (by decide +kernel)
theorem item67755218717293207 : PrimeCert.Good 11 67755218717293207 :=
  composite 37 (by decide +kernel)
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr6899 : Nat.Prime 6899 := by norm_num
theorem pr13799 : Nat.Prime 13799 := 
  lucas 7 [2, 6899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr7229 : Nat.Prime 7229 := by norm_num
theorem pr9685294863696917 : Nat.Prime 9685294863696917 := 
  lucas 2 [2, 2, 43, 271, 2083, 7229, 13799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr271, pr2083, pr7229, pr13799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item67797064045878451 : PrimeCert.Good 11 67797064045878451 :=
  fun _ => ⟨5, by decide, by decide, success [7, 9685294863696917] ⟨pr7, pr9685294863696917, trivial⟩ (by decide +kernel)⟩
theorem item67846007725128007 : PrimeCert.Good 11 67846007725128007 :=
  composite 233 (by decide +kernel)
theorem item67949873682321139 : PrimeCert.Good 11 67949873682321139 :=
  composite 4027 (by decide +kernel)
theorem item67959985085026423 : PrimeCert.Good 11 67959985085026423 :=
  composite 17807 (by decide +kernel)
theorem item67967539908878383 : PrimeCert.Good 11 67967539908878383 :=
  composite 17 (by decide +kernel)
theorem item68013620362850479 : PrimeCert.Good 11 68013620362850479 :=
  composite 317 (by decide +kernel)
theorem item68071323528746287 : PrimeCert.Good 11 68071323528746287 :=
  composite 241 (by decide +kernel)
theorem item68143731589576231 : PrimeCert.Good 11 68143731589576231 :=
  composite 3041 (by decide +kernel)
theorem item68154251181680203 : PrimeCert.Good 11 68154251181680203 :=
  composite 10874933 (by decide +kernel)
theorem item68229920113855639 : PrimeCert.Good 11 68229920113855639 :=
  composite 1545353 (by decide +kernel)
theorem item68289552915461287 : PrimeCert.Good 11 68289552915461287 :=
  composite 1741 (by decide +kernel)
theorem item68315302548939283 : PrimeCert.Good 11 68315302548939283 :=
  composite 19 (by decide +kernel)
theorem item68545486508907283 : PrimeCert.Good 11 68545486508907283 :=
  composite 233575747 (by decide +kernel)
theorem item68576182532513251 : PrimeCert.Good 11 68576182532513251 :=
  composite 1361 (by decide +kernel)
theorem item68632459338978007 : PrimeCert.Good 11 68632459338978007 :=
  composite 11 (by decide +kernel)
theorem item68770062840694723 : PrimeCert.Good 11 68770062840694723 :=
  composite 41 (by decide +kernel)
theorem item68815475589576679 : PrimeCert.Good 11 68815475589576679 :=
  composite 223 (by decide +kernel)
theorem item68830889709973003 : PrimeCert.Good 11 68830889709973003 :=
  composite 2339 (by decide +kernel)
theorem item68851579988601979 : PrimeCert.Good 11 68851579988601979 :=
  composite 23 (by decide +kernel)
theorem item68880884157481831 : PrimeCert.Good 11 68880884157481831 :=
  composite 23 (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr53017 : Nat.Prime 53017 := 
  lucas 5 [2, 2, 2, 3, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr12190613 : Nat.Prime 12190613 := 
  lucas 2 [2, 2, 7, 7, 37, 41, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr37, pr41, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76508287189 : Nat.Prime 76508287189 := 
  lucas 2 [2, 2, 3, 523, 12190613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr523, pr12190613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item68956077652286623 : PrimeCert.Good 11 68956077652286623 :=
  fun _ => ⟨1, by decide, by decide, success [17, 53017, 76508287189] ⟨pr17, pr53017, pr76508287189, trivial⟩ (by decide +kernel)⟩
theorem item69014826470841451 : PrimeCert.Good 11 69014826470841451 :=
  composite 1667 (by decide +kernel)
theorem item69026973350863651 : PrimeCert.Good 11 69026973350863651 :=
  composite 4960451 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr43867 : Nat.Prime 43867 := 
  lucas 3 [2, 3, 3, 2437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr438671 : Nat.Prime 438671 := 
  lucas 7 [2, 5, 43867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr73181 : Nat.Prime 73181 := 
  lucas 2 [2, 2, 5, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5076273247 : Nat.Prime 5076273247 := 
  lucas 3 [2, 3, 11, 1051, 73181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1051, pr73181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item69031229707576879 : PrimeCert.Good 11 69031229707576879 :=
  fun _ => ⟨5, by decide, by decide, success [31, 438671, 5076273247] ⟨pr31, pr438671, pr5076273247, trivial⟩ (by decide +kernel)⟩
theorem item69047422747679527 : PrimeCert.Good 11 69047422747679527 :=
  composite 93097 (by decide +kernel)
theorem item69065555201660707 : PrimeCert.Good 11 69065555201660707 :=
  composite 29 (by decide +kernel)
theorem item69094670085195451 : PrimeCert.Good 11 69094670085195451 :=
  composite 431 (by decide +kernel)
theorem item69206125588009603 : PrimeCert.Good 11 69206125588009603 :=
  composite 10957 (by decide +kernel)
theorem item69243920845787419 : PrimeCert.Good 11 69243920845787419 :=
  composite 23294263 (by decide +kernel)
theorem item69265448600290027 : PrimeCert.Good 11 69265448600290027 :=
  composite 47 (by decide +kernel)
theorem item69356657778916363 : PrimeCert.Good 11 69356657778916363 :=
  composite 43 (by decide +kernel)
theorem item69364217085918451 : PrimeCert.Good 11 69364217085918451 :=
  composite 167 (by decide +kernel)
theorem item69384323947104223 : PrimeCert.Good 11 69384323947104223 :=
  composite 55073 (by decide +kernel)
theorem item69426179007287803 : PrimeCert.Good 11 69426179007287803 :=
  composite 31 (by decide +kernel)
theorem item69501023966143051 : PrimeCert.Good 11 69501023966143051 :=
  composite 102451 (by decide +kernel)
theorem item69507299634848539 : PrimeCert.Good 11 69507299634848539 :=
  composite 87641 (by decide +kernel)
theorem item69521903508988123 : PrimeCert.Good 11 69521903508988123 :=
  composite 71 (by decide +kernel)
theorem item69583144416169651 : PrimeCert.Good 11 69583144416169651 :=
  composite 653 (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr4451 : Nat.Prime 4451 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr916907 : Nat.Prime 916907 := 
  lucas 2 [2, 103, 4451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr4451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5501443 : Nat.Prime 5501443 := 
  lucas 3 [2, 3, 916907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr916907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr385101011 : Nat.Prime 385101011 := 
  lucas 2 [2, 5, 7, 5501443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr5501443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7175202036953 : Nat.Prime 7175202036953 := 
  lucas 3 [2, 2, 2, 17, 137, 385101011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr137, pr385101011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item69620985364555087 : PrimeCert.Good 11 69620985364555087 :=
  fun _ => ⟨7, by decide, by decide, success [31, 313, 7175202036953] ⟨pr31, pr313, pr7175202036953, trivial⟩ (by decide +kernel)⟩
theorem item69637126046918983 : PrimeCert.Good 11 69637126046918983 :=
  composite 7 (by decide +kernel)
theorem item69656571671176807 : PrimeCert.Good 11 69656571671176807 :=
  composite 41 (by decide +kernel)
theorem item69698260623900787 : PrimeCert.Good 11 69698260623900787 :=
  composite 143592061 (by decide +kernel)
theorem item69699417813951703 : PrimeCert.Good 11 69699417813951703 :=
  composite 1761066947 (by decide +kernel)
theorem item69733348398459439 : PrimeCert.Good 11 69733348398459439 :=
  composite 167 (by decide +kernel)
theorem item69793491021573607 : PrimeCert.Good 11 69793491021573607 :=
  composite 17 (by decide +kernel)
theorem item69802983990763531 : PrimeCert.Good 11 69802983990763531 :=
  composite 11159 (by decide +kernel)
theorem item69918313598221327 : PrimeCert.Good 11 69918313598221327 :=
  composite 241 (by decide +kernel)
theorem item70047389720255551 : PrimeCert.Good 11 70047389720255551 :=
  composite 43 (by decide +kernel)
theorem item70093456602949123 : PrimeCert.Good 11 70093456602949123 :=
  composite 2940229 (by decide +kernel)
theorem item70094186691139339 : PrimeCert.Good 11 70094186691139339 :=
  composite 19 (by decide +kernel)
theorem item70123392285434503 : PrimeCert.Good 11 70123392285434503 :=
  composite 230507 (by decide +kernel)
theorem item70157161627390231 : PrimeCert.Good 11 70157161627390231 :=
  composite 1061 (by decide +kernel)
theorem item70205763058364851 : PrimeCert.Good 11 70205763058364851 :=
  composite 11939 (by decide +kernel)
theorem item70225282048585903 : PrimeCert.Good 11 70225282048585903 :=
  composite 41 (by decide +kernel)
theorem item70227946854026683 : PrimeCert.Good 11 70227946854026683 :=
  composite 362521 (by decide +kernel)
theorem item70238264217555823 : PrimeCert.Good 11 70238264217555823 :=
  composite 31 (by decide +kernel)
theorem item70294159340264707 : PrimeCert.Good 11 70294159340264707 :=
  composite 269 (by decide +kernel)
theorem item70326247850526427 : PrimeCert.Good 11 70326247850526427 :=
  composite 2617 (by decide +kernel)
theorem item70331653363946083 : PrimeCert.Good 11 70331653363946083 :=
  composite 5087 (by decide +kernel)
theorem item70346006000956879 : PrimeCert.Good 11 70346006000956879 :=
  composite 37 (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr27617 : Nat.Prime 27617 := 
  lucas 3 [2, 2, 2, 2, 2, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr22447 : Nat.Prime 22447 := 
  lucas 3 [2, 3, 3, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4959350393 : Nat.Prime 4959350393 := 
  lucas 3 [2, 2, 2, 22447, 27617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr22447, pr27617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70375096385921699 : Nat.Prime 70375096385921699 := 
  lucas 2 [2, 7, 239, 4241, 4959350393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr239, pr4241, pr4959350393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70375096385921707 : PrimeCert.Good 11 70375096385921707 :=
  fun _ => ⟨3, by decide, by decide, success [70375096385921699] ⟨pr70375096385921699, trivial⟩ (by decide +kernel)⟩
theorem item70384431901512787 : PrimeCert.Good 11 70384431901512787 :=
  composite 41 (by decide +kernel)
theorem item70470504870284131 : PrimeCert.Good 11 70470504870284131 :=
  composite 109 (by decide +kernel)
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr122401 : Nat.Prime 122401 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 5, 5, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3313 : Nat.Prime 3313 := by norm_num
theorem pr1762517 : Nat.Prime 1762517 := 
  lucas 2 [2, 2, 7, 19, 3313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr3313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3356387134325887 : Nat.Prime 3356387134325887 := 
  lucas 5 [2, 3, 2593, 122401, 1762517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2593, pr122401, pr1762517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70484129820843631 : PrimeCert.Good 11 70484129820843631 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 3356387134325887] ⟨pr3, pr7, pr3356387134325887, trivial⟩ (by decide +kernel)⟩
theorem item70487533264010983 : PrimeCert.Good 11 70487533264010983 :=
  composite 349 (by decide +kernel)
theorem item70566064144718479 : PrimeCert.Good 11 70566064144718479 :=
  composite 2153 (by decide +kernel)
theorem item70567496849919427 : PrimeCert.Good 11 70567496849919427 :=
  composite 15761 (by decide +kernel)
theorem item70619107153964839 : PrimeCert.Good 11 70619107153964839 :=
  composite 41 (by decide +kernel)
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr424175315929 : Nat.Prime 424175315929 := 
  lucas 33 [2, 2, 2, 3, 7, 13, 13, 29, 271, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr13, pr13, pr29, pr271, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10090282415319053 : Nat.Prime 10090282415319053 := 
  lucas 2 [2, 2, 19, 313, 424175315929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr313, pr424175315929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70631976907233403 : PrimeCert.Good 11 70631976907233403 :=
  fun _ => ⟨5, by decide, by decide, success [7, 10090282415319053] ⟨pr7, pr10090282415319053, trivial⟩ (by decide +kernel)⟩
theorem item70638494907015151 : PrimeCert.Good 11 70638494907015151 :=
  composite 29 (by decide +kernel)
theorem item70673341537340431 : PrimeCert.Good 11 70673341537340431 :=
  composite 10673191 (by decide +kernel)
theorem item70696785749874379 : PrimeCert.Good 11 70696785749874379 :=
  composite 3733 (by decide +kernel)
theorem item70739364288097807 : PrimeCert.Good 11 70739364288097807 :=
  composite 16194067 (by decide +kernel)
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr8747 : Nat.Prime 8747 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr145757 : Nat.Prime 145757 := 
  lucas 2 [2, 2, 13, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1166057 : Nat.Prime 1166057 := 
  lucas 3 [2, 2, 2, 145757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr145757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr380134583 : Nat.Prime 380134583 := 
  lucas 5 [2, 163, 1166057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr163, pr1166057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70763441637216283 : PrimeCert.Good 11 70763441637216283 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 3547, 8747, 380134583] ⟨pr2, pr3, pr3547, pr8747, pr380134583, trivial⟩ (by decide +kernel)⟩
theorem item70773452927678923 : PrimeCert.Good 11 70773452927678923 :=
  composite 2208277 (by decide +kernel)
theorem item70803111436409347 : PrimeCert.Good 11 70803111436409347 :=
  composite 67 (by decide +kernel)
theorem item70862419467186631 : PrimeCert.Good 11 70862419467186631 :=
  composite 23 (by decide +kernel)
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr16091 : Nat.Prime 16091 := 
  lucas 6 [2, 5, 1609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr482731 : Nat.Prime 482731 := 
  lucas 3 [2, 3, 5, 16091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr16091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28963861 : Nat.Prime 28963861 := 
  lucas 2 [2, 2, 3, 5, 482731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr482731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr70928715283790003 : Nat.Prime 70928715283790003 := 
  lucas 2 [2, 17, 47, 349, 4391, 28963861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr47, pr349, pr4391, pr28963861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70928715283790011 : PrimeCert.Good 11 70928715283790011 :=
  fun _ => ⟨3, by decide, by decide, success [70928715283790003] ⟨pr70928715283790003, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr47387 : Nat.Prime 47387 := 
  lucas 2 [2, 19, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147089249 : Nat.Prime 147089249 := 
  lucas 3 [2, 2, 2, 2, 2, 97, 47387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr97, pr47387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337853414527073 : Nat.Prime 337853414527073 := 
  lucas 3 [2, 2, 2, 2, 2, 179, 401, 147089249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr179, pr401, pr147089249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item70949217050685331 : PrimeCert.Good 11 70949217050685331 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 5, 7, 337853414527073] ⟨pr2, pr3, pr5, pr7, pr337853414527073, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [67444608256457983, 67447749611357287, 67558762677660703, 67600258329537187, 67622689314306403, 67623257562555139, 67629319565924239, 67636776734172403, 67671804899665339, 67720990486440103, 67755218717293207, 67797064045878451, 67846007725128007, 67949873682321139, 67959985085026423, 67967539908878383, 68013620362850479, 68071323528746287, 68143731589576231, 68154251181680203, 68229920113855639, 68289552915461287, 68315302548939283, 68545486508907283, 68576182532513251, 68632459338978007, 68770062840694723, 68815475589576679, 68830889709973003, 68851579988601979, 68880884157481831, 68956077652286623, 69014826470841451, 69026973350863651, 69031229707576879, 69047422747679527, 69065555201660707, 69094670085195451, 69206125588009603, 69243920845787419, 69265448600290027, 69356657778916363, 69364217085918451, 69384323947104223, 69426179007287803, 69501023966143051, 69507299634848539, 69521903508988123, 69583144416169651, 69620985364555087, 69637126046918983, 69656571671176807, 69698260623900787, 69699417813951703, 69733348398459439, 69793491021573607, 69802983990763531, 69918313598221327, 70047389720255551, 70093456602949123, 70094186691139339, 70123392285434503, 70157161627390231, 70205763058364851, 70225282048585903, 70227946854026683, 70238264217555823, 70294159340264707, 70326247850526427, 70331653363946083, 70346006000956879, 70375096385921707, 70384431901512787, 70470504870284131, 70484129820843631, 70487533264010983, 70566064144718479, 70567496849919427, 70619107153964839, 70631976907233403, 70638494907015151, 70673341537340431, 70696785749874379, 70739364288097807, 70763441637216283, 70773452927678923, 70803111436409347, 70862419467186631, 70928715283790011, 70949217050685331]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item67444608256457983 (
  cons item67447749611357287 (
  cons item67558762677660703 (
  cons item67600258329537187 (
  cons item67622689314306403 (
  cons item67623257562555139 (
  cons item67629319565924239 (
  cons item67636776734172403 (
  cons item67671804899665339 (
  cons item67720990486440103 (
  cons item67755218717293207 (
  cons item67797064045878451 (
  cons item67846007725128007 (
  cons item67949873682321139 (
  cons item67959985085026423 (
  cons item67967539908878383 (
  cons item68013620362850479 (
  cons item68071323528746287 (
  cons item68143731589576231 (
  cons item68154251181680203 (
  cons item68229920113855639 (
  cons item68289552915461287 (
  cons item68315302548939283 (
  cons item68545486508907283 (
  cons item68576182532513251 (
  cons item68632459338978007 (
  cons item68770062840694723 (
  cons item68815475589576679 (
  cons item68830889709973003 (
  cons item68851579988601979 (
  cons item68880884157481831 (
  cons item68956077652286623 (
  cons item69014826470841451 (
  cons item69026973350863651 (
  cons item69031229707576879 (
  cons item69047422747679527 (
  cons item69065555201660707 (
  cons item69094670085195451 (
  cons item69206125588009603 (
  cons item69243920845787419 (
  cons item69265448600290027 (
  cons item69356657778916363 (
  cons item69364217085918451 (
  cons item69384323947104223 (
  cons item69426179007287803 (
  cons item69501023966143051 (
  cons item69507299634848539 (
  cons item69521903508988123 (
  cons item69583144416169651 (
  cons item69620985364555087 (
  cons item69637126046918983 (
  cons item69656571671176807 (
  cons item69698260623900787 (
  cons item69699417813951703 (
  cons item69733348398459439 (
  cons item69793491021573607 (
  cons item69802983990763531 (
  cons item69918313598221327 (
  cons item70047389720255551 (
  cons item70093456602949123 (
  cons item70094186691139339 (
  cons item70123392285434503 (
  cons item70157161627390231 (
  cons item70205763058364851 (
  cons item70225282048585903 (
  cons item70227946854026683 (
  cons item70238264217555823 (
  cons item70294159340264707 (
  cons item70326247850526427 (
  cons item70331653363946083 (
  cons item70346006000956879 (
  cons item70375096385921707 (
  cons item70384431901512787 (
  cons item70470504870284131 (
  cons item70484129820843631 (
  cons item70487533264010983 (
  cons item70566064144718479 (
  cons item70567496849919427 (
  cons item70619107153964839 (
  cons item70631976907233403 (
  cons item70638494907015151 (
  cons item70673341537340431 (
  cons item70696785749874379 (
  cons item70739364288097807 (
  cons item70763441637216283 (
  cons item70773452927678923 (
  cons item70803111436409347 (
  cons item70862419467186631 (
  cons item70928715283790011 (
  cons item70949217050685331 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b22
