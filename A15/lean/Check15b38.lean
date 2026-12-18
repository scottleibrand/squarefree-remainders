import Extra
namespace Sieve.Check15b38
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr10163 : Nat.Prime 10163 := 
  lucas 2 [2, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr12227 : Nat.Prime 12227 := 
  lucas 2 [2, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr171179 : Nat.Prime 171179 := 
  lucas 2 [2, 7, 12227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr12227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr193670208811 : Nat.Prime 193670208811 := 
  lucas 3 [2, 3, 3, 5, 13, 967, 171179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr967, pr171179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item785339862526331023 : Extra.Classified 785339862526331023 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 19, 10163, 193670208811] ⟨pr3, pr7, pr19, pr10163, pr193670208811, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr345791 : Nat.Prime 345791 := 
  lucas 17 [2, 5, 151, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr151, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4149493 : Nat.Prime 4149493 := 
  lucas 5 [2, 2, 3, 345791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr345791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41494931 : Nat.Prime 41494931 := 
  lucas 2 [2, 5, 4149493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4149493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr17293 : Nat.Prime 17293 := 
  lucas 7 [2, 2, 3, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1625543 : Nat.Prime 1625543 := 
  lucas 5 [2, 47, 17293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr17293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1456486529 : Nat.Prime 1456486529 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 1625543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr1625543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item785678504302714871 : Extra.Classified 785678504302714871 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [13, 41494931, 1456486529] ⟨pr13, pr41494931, pr1456486529, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3041 : Nat.Prime 3041 := by norm_num
theorem pr1082597 : Nat.Prime 1082597 := 
  lucas 2 [2, 2, 89, 3041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89, pr3041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7793 : Nat.Prime 7793 := by norm_num
theorem pr155861 : Nat.Prime 155861 := 
  lucas 7 [2, 2, 5, 7793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr7761793946783 : Nat.Prime 7761793946783 := 
  lucas 5 [2, 23, 155861, 1082597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr155861, pr1082597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37442893999281193 : Nat.Prime 37442893999281193 := 
  lucas 5 [2, 2, 2, 3, 3, 67, 7761793946783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr67, pr7761793946783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item786300773984905117 : Extra.Classified 786300773984905117 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 37442893999281193] ⟨pr3, pr7, pr37442893999281193, trivial⟩ (by decide +kernel)⟩
theorem pr8117 : Nat.Prime 8117 := by norm_num
theorem pr64937 : Nat.Prime 64937 := 
  lucas 3 [2, 2, 2, 8117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr8117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr15649 : Nat.Prime 15649 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr71328143 : Nat.Prime 71328143 := 
  lucas 5 [2, 43, 53, 15649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr53, pr15649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr576616708013 : Nat.Prime 576616708013 := 
  lucas 2 [2, 2, 43, 47, 71328143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr47, pr71328143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item786318942533043809 : Extra.Classified 786318942533043809 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 64937, 576616708013] ⟨pr3, pr7, pr64937, pr576616708013, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr8741 : Nat.Prime 8741 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr42307 : Nat.Prime 42307 := 
  lucas 3 [2, 3, 11, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr2222809781 : Nat.Prime 2222809781 := 
  lucas 2 [2, 2, 5, 37, 71, 42307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr71, pr42307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item786489980790490391 : Extra.Classified 786489980790490391 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 103, 131, 8741, 2222809781] ⟨pr3, pr103, pr131, pr8741, pr2222809781, trivial⟩ (by decide +kernel)⟩
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr18313 : Nat.Prime 18313 := 
  lucas 10 [2, 2, 2, 3, 7, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr133387 : Nat.Prime 133387 := 
  lucas 2 [2, 3, 11, 43, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr43, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1811 : Nat.Prime 1811 := by norm_num
theorem pr10867 : Nat.Prime 10867 := 
  lucas 2 [2, 3, 1811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260809 : Nat.Prime 260809 := 
  lucas 7 [2, 2, 2, 3, 10867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr10867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item788070868694144039 : Extra.Classified 788070868694144039 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1237, 18313, 133387, 260809] ⟨pr1237, pr18313, pr133387, pr260809, trivial⟩ (by decide +kernel)⟩
theorem pr6659 : Nat.Prime 6659 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr98689 : Nat.Prime 98689 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr1199475971 : Nat.Prime 1199475971 := 
  lucas 2 [2, 5, 7, 11, 17, 43, 2131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr17, pr43, pr2131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item788259685035344537 : Extra.Classified 788259685035344537 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [6659, 98689, 1199475971] ⟨pr6659, pr98689, pr1199475971, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr1215881 : Nat.Prime 1215881 := 
  lucas 3 [2, 2, 2, 5, 113, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr113, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2431763 : Nat.Prime 2431763 := 
  lucas 2 [2, 1215881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1215881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29181157 : Nat.Prime 29181157 := 
  lucas 2 [2, 2, 3, 2431763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2431763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1050521653 : Nat.Prime 1050521653 := 
  lucas 2 [2, 2, 3, 3, 29181157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29181157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item791337542215530703 : Extra.Classified 791337542215530703 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 79, 97, 151, 1050521653] ⟨pr3, pr7, pr31, pr79, pr97, pr151, pr1050521653, trivial⟩ (by decide +kernel)⟩
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10303 : Nat.Prime 10303 := 
  lucas 3 [2, 3, 17, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61819 : Nat.Prime 61819 := 
  lucas 3 [2, 3, 10303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr9623 : Nat.Prime 9623 := by norm_num
theorem pr349661329 : Nat.Prime 349661329 := 
  lucas 7 [2, 2, 2, 2, 3, 757, 9623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr757, pr9623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item792021365588304139 : Extra.Classified 792021365588304139 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 3331, 61819, 349661329] ⟨pr11, pr3331, pr61819, pr349661329, trivial⟩ (by decide +kernel)⟩
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr809993 : Nat.Prime 809993 := 
  lucas 3 [2, 2, 2, 103, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr103, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr11981 : Nat.Prime 11981 := 
  lucas 2 [2, 2, 5, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1746814703941 : Nat.Prime 1746814703941 := 
  lucas 2 [2, 2, 3, 3, 5, 11981, 809993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11981, pr809993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item793261746538984003 : Extra.Classified 793261746538984003 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 19, 31, 257, 1746814703941] ⟨pr3, pr19, pr31, pr257, pr1746814703941, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr23669 : Nat.Prime 23669 := 
  lucas 2 [2, 2, 61, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6047 : Nat.Prime 6047 := by norm_num
theorem pr120941 : Nat.Prime 120941 := 
  lucas 2 [2, 2, 5, 6047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr6047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241883 : Nat.Prime 241883 := 
  lucas 2 [2, 120941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr120941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr5581 : Nat.Prime 5581 := by norm_num
theorem pr33487 : Nat.Prime 33487 := 
  lucas 6 [2, 3, 5581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138837103 : Nat.Prime 138837103 := 
  lucas 5 [2, 3, 691, 33487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr691, pr33487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item794860286758758137 : Extra.Classified 794860286758758137 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [23669, 241883, 138837103] ⟨pr23669, pr241883, pr138837103, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr509297 : Nat.Prime 509297 := 
  lucas 3 [2, 2, 2, 2, 139, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr139, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr28309 : Nat.Prime 28309 := 
  lucas 2 [2, 2, 3, 7, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331555009 : Nat.Prime 331555009 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 3, 61, 28309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr61, pr28309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1326220037 : Nat.Prime 1326220037 := 
  lucas 2 [2, 2, 331555009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr331555009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item794992746038559149 : Extra.Classified 794992746038559149 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 107, 509297, 1326220037] ⟨pr11, pr107, pr509297, pr1326220037, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr45214597 : Nat.Prime 45214597 := 
  lucas 2 [2, 2, 3, 3, 7, 23, 29, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr23, pr29, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr177841 : Nat.Prime 177841 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1257691553 : Nat.Prime 1257691553 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 17, 177841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr17, pr177841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17607681743 : Nat.Prime 17607681743 := 
  lucas 5 [2, 7, 1257691553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1257691553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item796124234114003083 : Extra.Classified 796124234114003083 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [45214597, 17607681743] ⟨pr45214597, pr17607681743, trivial⟩ (by decide +kernel)⟩
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr149817859 : Nat.Prime 149817859 := 
  lucas 2 [2, 3, 47, 97, 5477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr97, pr5477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6277 : Nat.Prime 6277 := by norm_num
theorem pr37663 : Nat.Prime 37663 := 
  lucas 3 [2, 3, 6277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2259781 : Nat.Prime 2259781 := 
  lucas 2 [2, 2, 3, 5, 37663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63273869 : Nat.Prime 63273869 := 
  lucas 3 [2, 2, 7, 2259781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2259781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5315004997 : Nat.Prime 5315004997 := 
  lucas 2 [2, 2, 3, 7, 63273869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr63273869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item796282669224841439 : Extra.Classified 796282669224841439 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [149817859, 5315004997] ⟨pr149817859, pr5315004997, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr6520193 : Nat.Prime 6520193 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 19, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr19, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr5939 : Nat.Prime 5939 := by norm_num
theorem pr1472264665150541 : Nat.Prime 1472264665150541 := 
  lucas 2 [2, 2, 5, 1901, 5939, 6520193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1901, pr5939, pr6520193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item799439713176744787 : Extra.Classified 799439713176744787 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 181, 1472264665150541] ⟨pr3, pr181, pr1472264665150541, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr315559 : Nat.Prime 315559 := 
  lucas 3 [2, 3, 3, 47, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr90217 : Nat.Prime 90217 := 
  lucas 22 [2, 2, 2, 3, 3, 7, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr478510969 : Nat.Prime 478510969 := 
  lucas 22 [2, 2, 2, 3, 13, 17, 90217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr17, pr90217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item799536754979027041 : Extra.Classified 799536754979027041 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 353, 315559, 478510969] ⟨pr3, pr5, pr353, pr315559, pr478510969, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr19163 : Nat.Prime 19163 := 
  lucas 2 [2, 11, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38327 : Nat.Prime 38327 := 
  lucas 5 [2, 19163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229963 : Nat.Prime 229963 := 
  lucas 14 [2, 3, 38327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr38327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr49129755247 : Nat.Prime 49129755247 := 
  lucas 5 [2, 3, 3, 11, 13, 83, 229963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr13, pr83, pr229963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item800943484836070937 : Extra.Classified 800943484836070937 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 7, 139, 1117, 49129755247] ⟨pr3, pr5, pr7, pr139, pr1117, pr49129755247, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr689113 : Nat.Prime 689113 := 
  lucas 5 [2, 2, 2, 3, 3, 17, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr17, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4134679 : Nat.Prime 4134679 := 
  lucas 3 [2, 3, 689113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr689113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15121 : Nat.Prime 15121 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr36623063 : Nat.Prime 36623063 := 
  lucas 5 [2, 7, 173, 15121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr173, pr15121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9229011877 : Nat.Prime 9229011877 := 
  lucas 5 [2, 2, 3, 3, 7, 36623063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr36623063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item801339033570232207 : Extra.Classified 801339033570232207 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 4134679, 9229011877] ⟨pr3, pr7, pr4134679, pr9229011877, trivial⟩ (by decide +kernel)⟩
theorem pr7489 : Nat.Prime 7489 := by norm_num
theorem pr74891 : Nat.Prime 74891 := 
  lucas 2 [2, 5, 7489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr58171 : Nat.Prime 58171 := 
  lucas 2 [2, 3, 5, 7, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10700709603151 : Nat.Prime 10700709603151 := 
  lucas 6 [2, 3, 5, 5, 7, 41, 4273, 58171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr41, pr4273, pr58171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item801386842889581573 : Extra.Classified 801386842889581573 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [74891, 10700709603151] ⟨pr74891, pr10700709603151, trivial⟩ (by decide +kernel)⟩
theorem pr45817 : Nat.Prime 45817 := 
  lucas 5 [2, 2, 2, 3, 23, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr39623 : Nat.Prime 39623 := 
  lucas 5 [2, 11, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37863104833 : Nat.Prime 37863104833 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 79, 39623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr79, pr39623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2498964918979 : Nat.Prime 2498964918979 := 
  lucas 2 [2, 3, 11, 37863104833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr37863104833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item801465529850026157 : Extra.Classified 801465529850026157 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 45817, 2498964918979] ⟨pr7, pr45817, pr2498964918979, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr37561 : Nat.Prime 37561 := 
  lucas 11 [2, 2, 2, 3, 5, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4583 : Nat.Prime 4583 := by norm_num
theorem pr2227339 : Nat.Prime 2227339 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 4583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr4583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3195611 : Nat.Prime 3195611 := 
  lucas 11 [2, 5, 11, 11, 19, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr19, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802044804275683123 : Extra.Classified 802044804275683123 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 37561, 2227339, 3195611] ⟨pr3, pr37561, pr2227339, pr3195611, trivial⟩ (by decide +kernel)⟩
theorem pr15467 : Nat.Prime 15467 := 
  lucas 5 [2, 11, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr70294854677 : Nat.Prime 70294854677 := 
  lucas 2 [2, 2, 307, 3701, 15467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr307, pr3701, pr15467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51877602751627 : Nat.Prime 51877602751627 := 
  lucas 7 [2, 3, 3, 41, 70294854677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr70294854677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802390881759414817 : Extra.Classified 802390881759414817 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [15467, 51877602751627] ⟨pr15467, pr51877602751627, trivial⟩ (by decide +kernel)⟩
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr67273 : Nat.Prime 67273 := 
  lucas 7 [2, 2, 2, 3, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4261 : Nat.Prime 4261 := by norm_num
theorem pr42611 : Nat.Prime 42611 := 
  lucas 2 [2, 5, 4261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4346323 : Nat.Prime 4346323 := 
  lucas 3 [2, 3, 17, 42611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr42611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76982072977 : Nat.Prime 76982072977 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 41, 4346323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr41, pr4346323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802716324284167267 : Extra.Classified 802716324284167267 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 31, 67273, 76982072977] ⟨pr5, pr31, pr67273, pr76982072977, trivial⟩ (by decide +kernel)⟩
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr2971 : Nat.Prime 2971 := by norm_num
theorem pr2246077 : Nat.Prime 2246077 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 2971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr2971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr372848783 : Nat.Prime 372848783 := 
  lucas 5 [2, 83, 2246077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr2246077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr989889656542889 : Nat.Prime 989889656542889 := 
  lucas 6 [2, 2, 2, 23, 47, 307, 372848783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr47, pr307, pr372848783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item802800511456283491 : Extra.Classified 802800511456283491 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [811, 989889656542889] ⟨pr811, pr989889656542889, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [785339862526331023, 785678504302714871, 786300773984905117, 786318942533043809, 786489980790490391, 788070868694144039, 788259685035344537, 791337542215530703, 792021365588304139, 793261746538984003, 794860286758758137, 794992746038559149, 796124234114003083, 796282669224841439, 799439713176744787, 799536754979027041, 800943484836070937, 801339033570232207, 801386842889581573, 801465529850026157, 802044804275683123, 802390881759414817, 802716324284167267, 802800511456283491]
theorem checked : Safe Extra.Classified entries :=
  cons item785339862526331023 (
  cons item785678504302714871 (
  cons item786300773984905117 (
  cons item786318942533043809 (
  cons item786489980790490391 (
  cons item788070868694144039 (
  cons item788259685035344537 (
  cons item791337542215530703 (
  cons item792021365588304139 (
  cons item793261746538984003 (
  cons item794860286758758137 (
  cons item794992746038559149 (
  cons item796124234114003083 (
  cons item796282669224841439 (
  cons item799439713176744787 (
  cons item799536754979027041 (
  cons item800943484836070937 (
  cons item801339033570232207 (
  cons item801386842889581573 (
  cons item801465529850026157 (
  cons item802044804275683123 (
  cons item802390881759414817 (
  cons item802716324284167267 (
  cons item802800511456283491 (nil))))))))))))))))))))))))
end Sieve.Check15b38
