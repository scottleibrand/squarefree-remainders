import Extra
namespace Sieve.Check15b69
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr879283 : Nat.Prime 879283 := 
  lucas 5 [2, 3, 3, 3, 19, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr34211 : Nat.Prime 34211 := 
  lucas 2 [2, 5, 11, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11973851 : Nat.Prime 11973851 := 
  lucas 2 [2, 5, 5, 7, 34211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr34211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1226864346464280721 : Extra.Classified 1226864346464280721 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 179, 879283, 11973851] ⟨pr3, pr7, pr31, pr179, pr879283, pr11973851, trivial⟩ (by decide +kernel)⟩
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr23021 : Nat.Prime 23021 := 
  lucas 2 [2, 2, 5, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46410337 : Nat.Prime 46410337 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 7, 23021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr23021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr464103371 : Nat.Prime 464103371 := 
  lucas 2 [2, 5, 46410337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr46410337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr66221 : Nat.Prime 66221 := 
  lucas 2 [2, 2, 5, 7, 11, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33905153 : Nat.Prime 33905153 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 66221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr66221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr881533979 : Nat.Prime 881533979 := 
  lucas 2 [2, 13, 33905153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr33905153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1227368673914830139 : Extra.Classified 1227368673914830139 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 464103371, 881533979] ⟨pr3, pr464103371, pr881533979, trivial⟩ (by decide +kernel)⟩
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr648119 : Nat.Prime 648119 := 
  lucas 17 [2, 541, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr541, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35092019918536261 : Nat.Prime 35092019918536261 := 
  lucas 2 [2, 2, 3, 5, 79, 2897, 3943, 648119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr79, pr2897, pr3943, pr648119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1228220697148769167 : Extra.Classified 1228220697148769167 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 7, 35092019918536261] ⟨pr5, pr7, pr35092019918536261, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr74441 : Nat.Prime 74441 := 
  lucas 3 [2, 2, 2, 5, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr6938731 : Nat.Prime 6938731 := 
  lucas 2 [2, 3, 3, 3, 5, 31, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr31, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033052148743 : Nat.Prime 1033052148743 := 
  lucas 5 [2, 74441, 6938731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr74441, pr6938731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1228659540055339331 : Extra.Classified 1228659540055339331 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 131, 1297, 1033052148743] ⟨pr7, pr131, pr1297, pr1033052148743, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr30509 : Nat.Prime 30509 := 
  lucas 2 [2, 2, 29, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr263911 : Nat.Prime 263911 := 
  lucas 17 [2, 3, 5, 19, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23224169 : Nat.Prime 23224169 := 
  lucas 6 [2, 2, 2, 11, 263911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr263911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr11717 : Nat.Prime 11717 := 
  lucas 2 [2, 2, 29, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1088470352693 : Nat.Prime 1088470352693 := 
  lucas 2 [2, 2, 11717, 23224169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11717, pr23224169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1228701253641497273 : Extra.Classified 1228701253641497273 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [37, 30509, 1088470352693] ⟨pr37, pr30509, pr1088470352693, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr692893 : Nat.Prime 692893 := 
  lucas 2 [2, 2, 3, 3, 19, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr162493 : Nat.Prime 162493 := 
  lucas 5 [2, 2, 3, 11, 1231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr1231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr974959 : Nat.Prime 974959 := 
  lucas 13 [2, 3, 162493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr162493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1229009316442004407 : Extra.Classified 1229009316442004407 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 41, 2113, 692893, 974959] ⟨pr3, pr7, pr41, pr2113, pr692893, pr974959, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr696961 : Nat.Prime 696961 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr125159131 : Nat.Prime 125159131 := 
  lucas 10 [2, 3, 3, 5, 523, 2659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr523, pr2659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8723103310089101 : Nat.Prime 8723103310089101 := 
  lucas 2 [2, 2, 5, 5, 696961, 125159131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr696961, pr125159131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1229957566722563249 : Extra.Classified 1229957566722563249 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 47, 8723103310089101] ⟨pr3, pr47, pr8723103310089101, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr3894529 : Nat.Prime 3894529 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr966107899 : Nat.Prime 966107899 := 
  lucas 10 [2, 3, 3, 3, 3, 7, 409, 2083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr409, pr2083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1230349020139555229 : Extra.Classified 1230349020139555229 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 109, 3894529, 966107899] ⟨pr3, pr109, pr3894529, pr966107899, trivial⟩ (by decide +kernel)⟩
theorem pr3581 : Nat.Prime 3581 := by norm_num
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr124799 : Nat.Prime 124799 := 
  lucas 11 [2, 23, 2713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr2713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2758998547 : Nat.Prime 2758998547 := 
  lucas 2 [2, 3, 3, 127, 643, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr127, pr643, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1233010849867716809 : Extra.Classified 1233010849867716809 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3581, 124799, 2758998547] ⟨pr3581, pr124799, pr2758998547, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr3931 : Nat.Prime 3931 := by norm_num
theorem pr199938523 : Nat.Prime 199938523 := 
  lucas 3 [2, 3, 7, 7, 173, 3931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr173, pr3931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93171351719 : Nat.Prime 93171351719 := 
  lucas 17 [2, 233, 199938523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr199938523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1233106721357118637 : Extra.Classified 1233106721357118637 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 73, 223, 271, 93171351719] ⟨pr3, pr73, pr223, pr271, pr93171351719, trivial⟩ (by decide +kernel)⟩
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr47717612143 : Nat.Prime 47717612143 := 
  lucas 3 [2, 3, 947, 2029, 4139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr947, pr2029, pr4139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29364655031007913 : Nat.Prime 29364655031007913 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 7, 11, 37, 47717612143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr37, pr47717612143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1233315511302332347 : Nat.Prime 1233315511302332347 := 
  lucas 3 [2, 3, 7, 29364655031007913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr29364655031007913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1233315511302348731 : Extra.Classified 1233315511302348731 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1233315511302332347] ⟨pr1233315511302332347, trivial⟩ (by decide +kernel)⟩
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr21031 : Nat.Prime 21031 := 
  lucas 12 [2, 3, 5, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr166693 : Nat.Prime 166693 := 
  lucas 5 [2, 2, 3, 29, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr176023691 : Nat.Prime 176023691 := 
  lucas 2 [2, 5, 157, 191, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr157, pr191, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr352047383 : Nat.Prime 352047383 := 
  lucas 5 [2, 176023691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr176023691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1234179721569648037 : Extra.Classified 1234179721569648037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [21031, 166693, 352047383] ⟨pr21031, pr166693, pr352047383, trivial⟩ (by decide +kernel)⟩
theorem pr9403 : Nat.Prime 9403 := by norm_num
theorem pr2447 : Nat.Prime 2447 := by norm_num
theorem pr19577 : Nat.Prime 19577 := 
  lucas 3 [2, 2, 2, 2447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2936551 : Nat.Prime 2936551 := 
  lucas 19 [2, 3, 5, 5, 19577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr19577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr15859 : Nat.Prime 15859 := 
  lucas 2 [2, 3, 3, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr158591 : Nat.Prime 158591 := 
  lucas 11 [2, 5, 15859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr931421119283 : Nat.Prime 931421119283 := 
  lucas 2 [2, 158591, 2936551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr158591, pr2936551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1234899542631145421 : Extra.Classified 1234899542631145421 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 47, 9403, 931421119283] ⟨pr3, pr47, pr9403, pr931421119283, trivial⟩ (by decide +kernel)⟩
theorem pr3023 : Nat.Prime 3023 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr168743 : Nat.Prime 168743 := 
  lucas 5 [2, 7, 17, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4049833 : Nat.Prime 4049833 := 
  lucas 5 [2, 2, 2, 3, 168743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr168743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2957 : Nat.Prime 2957 := by norm_num
theorem pr136303504052143 : Nat.Prime 136303504052143 := 
  lucas 5 [2, 3, 7, 271, 2957, 4049833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr271, pr2957, pr4049833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1236136478248884899 : Extra.Classified 1236136478248884899 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 3023, 136303504052143] ⟨pr3, pr3023, pr136303504052143, trivial⟩ (by decide +kernel)⟩
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr9109 : Nat.Prime 9109 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr707669 : Nat.Prime 707669 := 
  lucas 2 [2, 2, 13, 31, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr31, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1415339 : Nat.Prime 1415339 := 
  lucas 2 [2, 707669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr707669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr3756309707 : Nat.Prime 3756309707 := 
  lucas 2 [2, 1327, 1415339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1327, pr1415339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1236608592100337891 : Extra.Classified 1236608592100337891 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 1721, 9109, 3756309707] ⟨pr3, pr7, pr1721, pr9109, pr3756309707, trivial⟩ (by decide +kernel)⟩
theorem pr1663 : Nat.Prime 1663 := by norm_num
theorem pr8700817 : Nat.Prime 8700817 := 
  lucas 7 [2, 2, 2, 2, 3, 109, 1663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr109, pr1663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr97373 : Nat.Prime 97373 := 
  lucas 2 [2, 2, 11, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2632186937 : Nat.Prime 2632186937 := 
  lucas 3 [2, 2, 2, 31, 109, 97373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr109, pr97373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47379364867 : Nat.Prime 47379364867 := 
  lucas 3 [2, 3, 3, 2632186937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2632186937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1236717549851989529 : Extra.Classified 1236717549851989529 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 8700817, 47379364867] ⟨pr3, pr8700817, pr47379364867, trivial⟩ (by decide +kernel)⟩
theorem pr2843 : Nat.Prime 2843 := by norm_num
theorem pr4481 : Nat.Prime 4481 := by norm_num
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr21787 : Nat.Prime 21787 := 
  lucas 23 [2, 3, 3631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr185681 : Nat.Prime 185681 := 
  lucas 3 [2, 2, 2, 2, 5, 11, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97090366729 : Nat.Prime 97090366729 := 
  lucas 7 [2, 2, 2, 3, 21787, 185681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr21787, pr185681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1236881076407861123 : Extra.Classified 1236881076407861123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2843, 4481, 97090366729] ⟨pr2843, pr4481, pr97090366729, trivial⟩ (by decide +kernel)⟩
theorem pr6397 : Nat.Prime 6397 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr336328673 : Nat.Prime 336328673 := 
  lucas 3 [2, 2, 2, 2, 2, 31, 53, 6397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr31, pr53, pr6397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr149969 : Nat.Prime 149969 := 
  lucas 3 [2, 2, 2, 2, 7, 13, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr13, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176737817163024049 : Nat.Prime 176737817163024049 := 
  lucas 19 [2, 2, 2, 2, 3, 73, 149969, 336328673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr73, pr149969, pr336328673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1237164720141168407 : Extra.Classified 1237164720141168407 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 176737817163024049] ⟨pr7, pr176737817163024049, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr257443 : Nat.Prime 257443 := 
  lucas 3 [2, 3, 107, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1483901453 : Nat.Prime 1483901453 := 
  lucas 2 [2, 2, 11, 131, 257443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr131, pr257443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249877133473577 : Nat.Prime 249877133473577 := 
  lucas 3 [2, 2, 2, 7, 31, 97, 1483901453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr31, pr97, pr1483901453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176913010499292517 : Nat.Prime 176913010499292517 := 
  lucas 5 [2, 2, 3, 59, 249877133473577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59, pr249877133473577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1238391073495047683 : Extra.Classified 1238391073495047683 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 176913010499292517] ⟨pr7, pr176913010499292517, trivial⟩ (by decide +kernel)⟩
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr384589 : Nat.Prime 384589 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4615069 : Nat.Prime 4615069 := 
  lucas 14 [2, 2, 3, 384589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr384589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr28580333 : Nat.Prime 28580333 := 
  lucas 2 [2, 2, 11, 17, 19, 2011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr17, pr19, pr2011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1238938661615118473 : Extra.Classified 1238938661615118473 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 31, 101, 4615069, 28580333] ⟨pr3, pr31, pr101, pr4615069, pr28580333, trivial⟩ (by decide +kernel)⟩
theorem pr35771 : Nat.Prime 35771 := 
  lucas 6 [2, 5, 7, 7, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr126228997 : Nat.Prime 126228997 := 
  lucas 2 [2, 2, 3, 3, 3, 29, 41, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr29, pr41, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr930159515047523 : Nat.Prime 930159515047523 := 
  lucas 2 [2, 103, 35771, 126228997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr35771, pr126228997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1239902633558348671 : Extra.Classified 1239902633558348671 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 43, 930159515047523] ⟨pr31, pr43, pr930159515047523, trivial⟩ (by decide +kernel)⟩
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr48187 : Nat.Prime 48187 := 
  lucas 2 [2, 3, 3, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr66653 : Nat.Prime 66653 := 
  lucas 2 [2, 2, 19, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr41221 : Nat.Prime 41221 := 
  lucas 2 [2, 2, 3, 3, 5, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1225386477599 : Nat.Prime 1225386477599 := 
  lucas 7 [2, 223, 41221, 66653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr223, pr41221, pr66653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1240001662117323289 : Extra.Classified 1240001662117323289 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 48187, 1225386477599] ⟨pr3, pr7, pr48187, pr1225386477599, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1090627 : Nat.Prime 1090627 := 
  lucas 3 [2, 3, 67, 2713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr2713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2174509562633 : Nat.Prime 2174509562633 := 
  lucas 3 [2, 2, 2, 11, 139, 163, 1090627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr139, pr163, pr1090627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1240298938844173237 : Extra.Classified 1240298938844173237 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 157, 173, 2174509562633] ⟨pr3, pr7, pr157, pr173, pr2174509562633, trivial⟩ (by decide +kernel)⟩
theorem pr283009 : Nat.Prime 283009 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 2, 3, 11, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64526053 : Nat.Prime 64526053 := 
  lucas 2 [2, 2, 3, 19, 283009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr283009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr35443308007531447 : Nat.Prime 35443308007531447 := 
  lucas 3 [2, 3, 11, 23, 233, 1553, 64526053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr23, pr233, pr1553, pr64526053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1240515780263608837 : Extra.Classified 1240515780263608837 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 35443308007531447] ⟨pr5, pr7, pr35443308007531447, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1226864346464280721, 1227368673914830139, 1228220697148769167, 1228659540055339331, 1228701253641497273, 1229009316442004407, 1229957566722563249, 1230349020139555229, 1233010849867716809, 1233106721357118637, 1233315511302348731, 1234179721569648037, 1234899542631145421, 1236136478248884899, 1236608592100337891, 1236717549851989529, 1236881076407861123, 1237164720141168407, 1238391073495047683, 1238938661615118473, 1239902633558348671, 1240001662117323289, 1240298938844173237, 1240515780263608837]
theorem checked : Safe Extra.Classified entries :=
  cons item1226864346464280721 (
  cons item1227368673914830139 (
  cons item1228220697148769167 (
  cons item1228659540055339331 (
  cons item1228701253641497273 (
  cons item1229009316442004407 (
  cons item1229957566722563249 (
  cons item1230349020139555229 (
  cons item1233010849867716809 (
  cons item1233106721357118637 (
  cons item1233315511302348731 (
  cons item1234179721569648037 (
  cons item1234899542631145421 (
  cons item1236136478248884899 (
  cons item1236608592100337891 (
  cons item1236717549851989529 (
  cons item1236881076407861123 (
  cons item1237164720141168407 (
  cons item1238391073495047683 (
  cons item1238938661615118473 (
  cons item1239902633558348671 (
  cons item1240001662117323289 (
  cons item1240298938844173237 (
  cons item1240515780263608837 (nil))))))))))))))))))))))))
end Sieve.Check15b69
