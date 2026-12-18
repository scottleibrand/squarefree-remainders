import Extra
namespace Sieve.Check15b80
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr274324838783 : Nat.Prime 274324838783 := 
  lucas 5 [2, 137, 227, 1993, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr227, pr1993, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1392703040202251033 : Extra.Classified 1392703040202251033 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [31, 389, 421, 274324838783] ⟨pr31, pr389, pr421, pr274324838783, trivial⟩ (by decide +kernel)⟩
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11173 : Nat.Prime 11173 := 
  lucas 5 [2, 2, 3, 7, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111731 : Nat.Prime 111731 := 
  lucas 2 [2, 5, 11173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr8715019 : Nat.Prime 8715019 := 
  lucas 2 [2, 3, 13, 111731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr111731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr26232207191 : Nat.Prime 26232207191 := 
  lucas 7 [2, 5, 7, 43, 8715019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr43, pr8715019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1395175101669091399 : Nat.Prime 1395175101669091399 := 
  lucas 3 [2, 3, 769, 11527, 26232207191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr769, pr11527, pr26232207191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1395175101669092423 : Extra.Classified 1395175101669092423 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1395175101669091399] ⟨pr1395175101669091399, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr6521 : Nat.Prime 6521 := by norm_num
theorem pr13043 : Nat.Prime 13043 := 
  lucas 2 [2, 6521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39781151 : Nat.Prime 39781151 := 
  lucas 7 [2, 5, 5, 61, 13043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr61, pr13043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79562303 : Nat.Prime 79562303 := 
  lucas 5 [2, 39781151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39781151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr2546471069819 : Nat.Prime 2546471069819 := 
  lucas 2 [2, 13, 1231, 79562303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1231, pr79562303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1395682596301747639 : Extra.Classified 1395682596301747639 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5, 61, 599, 2546471069819] ⟨pr3, pr5, pr61, pr599, pr2546471069819, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr1091047 : Nat.Prime 1091047 := 
  lucas 5 [2, 3, 11, 61, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr61, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr530248843 : Nat.Prime 530248843 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 1091047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr1091047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23869 : Nat.Prime 23869 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75939057801403 : Nat.Prime 75939057801403 := 
  lucas 2 [2, 3, 23869, 530248843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23869, pr530248843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1395835821447588607 : Extra.Classified 1395835821447588607 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 11, 557, 75939057801403] ⟨pr3, pr11, pr557, pr75939057801403, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr332569 : Nat.Prime 332569 := 
  lucas 7 [2, 2, 2, 3, 3, 31, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr31, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr21341 : Nat.Prime 21341 := 
  lucas 2 [2, 2, 5, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr896323 : Nat.Prime 896323 := 
  lucas 7 [2, 3, 7, 21341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr21341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr160372013157407 : Nat.Prime 160372013157407 := 
  lucas 5 [2, 269, 332569, 896323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr269, pr332569, pr896323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1397000606614172381 : Extra.Classified 1397000606614172381 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [31, 281, 160372013157407] ⟨pr31, pr281, pr160372013157407, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr19211 : Nat.Prime 19211 := 
  lucas 6 [2, 5, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr346949161543 : Nat.Prime 346949161543 := 
  lucas 3 [2, 3, 3, 3, 3, 23, 37, 131, 19211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr23, pr37, pr131, pr19211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1397179192347607477 : Extra.Classified 1397179192347607477 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [37, 127, 857, 346949161543] ⟨pr37, pr127, pr857, pr346949161543, trivial⟩ (by decide +kernel)⟩
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr22453 : Nat.Prime 22453 := 
  lucas 5 [2, 2, 3, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr35933 : Nat.Prime 35933 := 
  lucas 2 [2, 2, 13, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212795227 : Nat.Prime 212795227 := 
  lucas 3 [2, 3, 3, 7, 47, 35933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr47, pr35933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3404723633 : Nat.Prime 3404723633 := 
  lucas 3 [2, 2, 2, 2, 212795227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr212795227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3663482629109 : Nat.Prime 3663482629109 := 
  lucas 2 [2, 2, 269, 3404723633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr269, pr3404723633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1398354983013534473 : Extra.Classified 1398354983013534473 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 22453, 3663482629109] ⟨pr17, pr22453, pr3663482629109, trivial⟩ (by decide +kernel)⟩
theorem pr2347 : Nat.Prime 2347 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr126433 : Nat.Prime 126433 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr60737 : Nat.Prime 60737 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4008643 : Nat.Prime 4008643 := 
  lucas 2 [2, 3, 11, 60737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr60737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16034573 : Nat.Prime 16034573 := 
  lucas 2 [2, 2, 4008643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4008643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198675318474683 : Nat.Prime 198675318474683 := 
  lucas 2 [2, 7, 7, 126433, 16034573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr126433, pr16034573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1398872917380244027 : Extra.Classified 1398872917380244027 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 2347, 198675318474683] ⟨pr3, pr2347, pr198675318474683, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1489 : Nat.Prime 1489 := by norm_num
theorem pr8849 : Nat.Prime 8849 := by norm_num
theorem pr106189 : Nat.Prime 106189 := 
  lucas 6 [2, 2, 3, 8849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5734207 : Nat.Prime 5734207 := 
  lucas 5 [2, 3, 3, 3, 106189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr106189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34152936893 : Nat.Prime 34152936893 := 
  lucas 2 [2, 2, 1489, 5734207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1489, pr5734207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549587052709197 : Nat.Prime 1549587052709197 := 
  lucas 6 [2, 2, 3, 19, 199, 34152936893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr199, pr34152936893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1399277108596404899 : Extra.Classified 1399277108596404899 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 43, 1549587052709197] ⟨pr3, pr7, pr43, pr1549587052709197, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr149249 : Nat.Prime 149249 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1790989 : Nat.Prime 1790989 := 
  lucas 2 [2, 2, 3, 149249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr149249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193426813 : Nat.Prime 193426813 := 
  lucas 2 [2, 2, 3, 3, 3, 1790989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr1790989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr492077812273 : Nat.Prime 492077812273 := 
  lucas 5 [2, 2, 2, 2, 3, 53, 193426813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr53, pr193426813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1399294610481057133 : Extra.Classified 1399294610481057133 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 7, 113, 719, 492077812273] ⟨pr5, pr7, pr113, pr719, pr492077812273, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1241827 : Nat.Prime 1241827 := 
  lucas 2 [2, 3, 139, 1489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr1489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr19373 : Nat.Prime 19373 := 
  lucas 2 [2, 2, 29, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3079 : Nat.Prime 3079 := by norm_num
theorem pr7993028579 : Nat.Prime 7993028579 := 
  lucas 2 [2, 67, 3079, 19373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr3079, pr19373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1399560176865514549 : Extra.Classified 1399560176865514549 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 47, 1241827, 7993028579] ⟨pr3, pr47, pr1241827, pr7993028579, trivial⟩ (by decide +kernel)⟩
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr1714957 : Nat.Prime 1714957 := 
  lucas 2 [2, 2, 3, 241, 593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr241, pr593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr2223701 : Nat.Prime 2223701 := 
  lucas 11 [2, 2, 5, 5, 37, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr37, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1399867079152402037 : Extra.Classified 1399867079152402037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 37, 3307, 1714957, 2223701] ⟨pr3, pr37, pr3307, pr1714957, pr2223701, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr9293 : Nat.Prime 9293 := by norm_num
theorem pr18587 : Nat.Prime 18587 := 
  lucas 2 [2, 9293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr123343333 : Nat.Prime 123343333 := 
  lucas 2 [2, 2, 3, 7, 79, 18587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr79, pr18587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr16657 : Nat.Prime 16657 := 
  lucas 5 [2, 2, 2, 2, 3, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66629 : Nat.Prime 66629 := 
  lucas 2 [2, 2, 16657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr16657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr533033 : Nat.Prime 533033 := 
  lucas 3 [2, 2, 2, 66629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr66629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr3784534301 : Nat.Prime 3784534301 := 
  lucas 2 [2, 2, 5, 5, 71, 533033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr71, pr533033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1400391223614496723 : Extra.Classified 1400391223614496723 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 123343333, 3784534301] ⟨pr3, pr123343333, pr3784534301, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr26861 : Nat.Prime 26861 := 
  lucas 2 [2, 2, 5, 17, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr10333 : Nat.Prime 10333 := 
  lucas 5 [2, 2, 3, 3, 7, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247993 : Nat.Prime 247993 := 
  lucas 5 [2, 2, 2, 3, 10333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr10333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1400446322945836987 : Extra.Classified 1400446322945836987 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 23, 281, 1549, 26861, 247993] ⟨pr3, pr7, pr23, pr281, pr1549, pr26861, pr247993, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr7573 : Nat.Prime 7573 := by norm_num
theorem pr77547521 : Nat.Prime 77547521 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr512278923727 : Nat.Prime 512278923727 := 
  lucas 3 [2, 3, 3, 367, 77547521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr367, pr77547521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1400554696822982471 : Extra.Classified 1400554696822982471 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 101, 1289, 512278923727] ⟨pr3, pr7, pr101, pr1289, pr512278923727, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr1043591 : Nat.Prime 1043591 := 
  lucas 19 [2, 5, 79, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr79, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151637 : Nat.Prime 151637 := 
  lucas 2 [2, 2, 167, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr167, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr374095928015989 : Nat.Prime 374095928015989 := 
  lucas 2 [2, 2, 3, 197, 151637, 1043591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr197, pr151637, pr1043591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1400989250419878809 : Extra.Classified 1400989250419878809 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 107, 374095928015989] ⟨pr5, pr7, pr107, pr374095928015989, trivial⟩ (by decide +kernel)⟩
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1182283 : Nat.Prime 1182283 := 
  lucas 7 [2, 3, 17, 67, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr67, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr504017 : Nat.Prime 504017 := 
  lucas 3 [2, 2, 2, 2, 17, 17, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr17, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60482041 : Nat.Prime 60482041 := 
  lucas 23 [2, 2, 2, 3, 5, 504017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr504017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1402464611595655687 : Extra.Classified 1402464611595655687 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 1783, 1182283, 60482041] ⟨pr11, pr1783, pr1182283, pr60482041, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr287327 : Nat.Prime 287327 := 
  lucas 10 [2, 13, 43, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr43, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr264340841 : Nat.Prime 264340841 := 
  lucas 3 [2, 2, 2, 5, 23, 287327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr23, pr287327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr59119 : Nat.Prime 59119 := 
  lucas 3 [2, 3, 59, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr236477 : Nat.Prime 236477 := 
  lucas 2 [2, 2, 59119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16080437 : Nat.Prime 16080437 := 
  lucas 2 [2, 2, 17, 236477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr236477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5306544211 : Nat.Prime 5306544211 := 
  lucas 2 [2, 3, 5, 11, 16080437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr16080437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1402736359539421453 : Extra.Classified 1402736359539421453 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [264340841, 5306544211] ⟨pr264340841, pr5306544211, trivial⟩ (by decide +kernel)⟩
theorem pr9749 : Nat.Prime 9749 := by norm_num
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr10799 : Nat.Prime 10799 := 
  lucas 19 [2, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr171719 : Nat.Prime 171719 := 
  lucas 7 [2, 23, 3733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr3733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2060629 : Nat.Prime 2060629 := 
  lucas 11 [2, 2, 3, 171719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr171719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173092837 : Nat.Prime 173092837 := 
  lucas 2 [2, 2, 3, 7, 2060629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr2060629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1403180151557221507 : Extra.Classified 1403180151557221507 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 11, 9749, 10799, 173092837] ⟨pr7, pr11, pr9749, pr10799, pr173092837, trivial⟩ (by decide +kernel)⟩
theorem pr5591 : Nat.Prime 5591 := by norm_num
theorem pr849833 : Nat.Prime 849833 := 
  lucas 3 [2, 2, 2, 19, 5591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr5591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr19309 : Nat.Prime 19309 := 
  lucas 6 [2, 2, 3, 1609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13331 : Nat.Prime 13331 := 
  lucas 2 [2, 5, 31, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8558503 : Nat.Prime 8558503 := 
  lucas 3 [2, 3, 107, 13331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107, pr13331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1652561344271 : Nat.Prime 1652561344271 := 
  lucas 13 [2, 5, 19309, 8558503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19309, pr8558503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1404401164885856999 : Extra.Classified 1404401164885856999 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [849833, 1652561344271] ⟨pr849833, pr1652561344271, trivial⟩ (by decide +kernel)⟩
theorem pr6612871 : Nat.Prime 6612871 := 
  lucas 3 [2, 3, 5, 11, 29, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr29, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr61469 : Nat.Prime 61469 := 
  lucas 2 [2, 2, 11, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1078166261 : Nat.Prime 1078166261 := 
  lucas 2 [2, 2, 5, 877, 61469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr877, pr61469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1404565556907434303 : Extra.Classified 1404565556907434303 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [197, 6612871, 1078166261] ⟨pr197, pr6612871, pr1078166261, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr51169 : Nat.Prime 51169 := 
  lucas 14 [2, 2, 2, 2, 2, 3, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr11677 : Nat.Prime 11677 := 
  lucas 2 [2, 2, 3, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr630559 : Nat.Prime 630559 := 
  lucas 3 [2, 3, 3, 3, 11677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2522237 : Nat.Prime 2522237 := 
  lucas 2 [2, 2, 630559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr630559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20177897 : Nat.Prime 20177897 := 
  lucas 3 [2, 2, 2, 2522237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2522237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27159449363 : Nat.Prime 27159449363 := 
  lucas 2 [2, 673, 20177897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr673, pr20177897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1405008804964356841 : Extra.Classified 1405008804964356841 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 337, 51169, 27159449363] ⟨pr3, pr337, pr51169, pr27159449363, trivial⟩ (by decide +kernel)⟩
theorem pr6653 : Nat.Prime 6653 := by norm_num
theorem pr239509 : Nat.Prime 239509 := 
  lucas 2 [2, 2, 3, 3, 6653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr6653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38800459 : Nat.Prime 38800459 := 
  lucas 3 [2, 3, 3, 3, 3, 239509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr239509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr93887 : Nat.Prime 93887 := 
  lucas 5 [2, 13, 23, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr23, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr517317371 : Nat.Prime 517317371 := 
  lucas 2 [2, 5, 19, 29, 93887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr29, pr93887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1034634743 : Nat.Prime 1034634743 := 
  lucas 5 [2, 517317371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr517317371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1405050602401146299 : Extra.Classified 1405050602401146299 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 38800459, 1034634743] ⟨pr5, pr7, pr38800459, pr1034634743, trivial⟩ (by decide +kernel)⟩
theorem pr24517 : Nat.Prime 24517 := 
  lucas 5 [2, 2, 3, 3, 3, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr89849 : Nat.Prime 89849 := 
  lucas 3 [2, 2, 2, 11, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr2126191 : Nat.Prime 2126191 := 
  lucas 6 [2, 3, 5, 11, 17, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr17, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr382072270319 : Nat.Prime 382072270319 := 
  lucas 11 [2, 89849, 2126191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89849, pr2126191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr468363292570546151 : Nat.Prime 468363292570546151 := 
  lucas 7 [2, 5, 5, 24517, 382072270319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr24517, pr382072270319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1405089877711639477 : Extra.Classified 1405089877711639477 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 468363292570546151] ⟨pr3, pr468363292570546151, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1392703040202251033, 1395175101669092423, 1395682596301747639, 1395835821447588607, 1397000606614172381, 1397179192347607477, 1398354983013534473, 1398872917380244027, 1399277108596404899, 1399294610481057133, 1399560176865514549, 1399867079152402037, 1400391223614496723, 1400446322945836987, 1400554696822982471, 1400989250419878809, 1402464611595655687, 1402736359539421453, 1403180151557221507, 1404401164885856999, 1404565556907434303, 1405008804964356841, 1405050602401146299, 1405089877711639477]
theorem checked : Safe Extra.Classified entries :=
  cons item1392703040202251033 (
  cons item1395175101669092423 (
  cons item1395682596301747639 (
  cons item1395835821447588607 (
  cons item1397000606614172381 (
  cons item1397179192347607477 (
  cons item1398354983013534473 (
  cons item1398872917380244027 (
  cons item1399277108596404899 (
  cons item1399294610481057133 (
  cons item1399560176865514549 (
  cons item1399867079152402037 (
  cons item1400391223614496723 (
  cons item1400446322945836987 (
  cons item1400554696822982471 (
  cons item1400989250419878809 (
  cons item1402464611595655687 (
  cons item1402736359539421453 (
  cons item1403180151557221507 (
  cons item1404401164885856999 (
  cons item1404565556907434303 (
  cons item1405008804964356841 (
  cons item1405050602401146299 (
  cons item1405089877711639477 (nil))))))))))))))))))))))))
end Sieve.Check15b80
