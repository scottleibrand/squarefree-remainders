import Basic
namespace Sieve.Rem14b12
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr24267481531 : Nat.Prime 24267481531 := 
  lucas 10 [2, 3, 5, 19, 53, 739, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr53, pr739, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item151768028667983989 : Certify.Good 14 151768028667983989 :=
  ⟨9, by decide, by decide, by decide, success [83, 151, 499, 24267481531] ⟨pr83, pr151, pr499, pr24267481531, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr20032391 : Nat.Prime 20032391 := 
  lucas 7 [2, 5, 7, 419, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr419, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr61715611 : Nat.Prime 61715611 := 
  lucas 11 [2, 3, 3, 5, 11, 17, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr17, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item152066283793775887 : Certify.Good 14 152066283793775887 :=
  ⟨6, by decide, by decide, by decide, success [3, 41, 20032391, 61715611] ⟨pr3, pr41, pr20032391, pr61715611, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr25759 : Nat.Prime 25759 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112068135761 : Nat.Prime 112068135761 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 17, 457, 25759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr17, pr457, pr25759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr465306899679673 : Nat.Prime 465306899679673 := 
  lucas 5 [2, 2, 2, 3, 173, 112068135761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr173, pr112068135761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item152155356195257167 : Certify.Good 14 152155356195257167 :=
  ⟨12, by decide, by decide, by decide, success [3, 109, 465306899679673] ⟨pr3, pr109, pr465306899679673, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr225161 : Nat.Prime 225161 := 
  lucas 3 [2, 2, 2, 5, 13, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr278749319 : Nat.Prime 278749319 := 
  lucas 7 [2, 619, 225161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr619, pr225161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr215751972907 : Nat.Prime 215751972907 := 
  lucas 5 [2, 3, 3, 43, 278749319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr278749319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7767071024653 : Nat.Prime 7767071024653 := 
  lucas 5 [2, 2, 3, 3, 215751972907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr215751972907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46602426147919 : Nat.Prime 46602426147919 := 
  lucas 11 [2, 3, 7767071024653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7767071024653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item152156921372956559 : Certify.Good 14 152156921372956559 :=
  ⟨10, by decide, by decide, by decide, success [5, 653, 46602426147919] ⟨pr5, pr653, pr46602426147919, trivial⟩ (by decide +kernel)⟩
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr592129 : Nat.Prime 592129 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8887 : Nat.Prime 8887 := by norm_num
theorem pr99534401 : Nat.Prime 99534401 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 5, 7, 8887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr7, pr8887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item152588424598668389 : Certify.Good 14 152588424598668389 :=
  ⟨3, by decide, by decide, by decide, success [3, 863, 592129, 99534401] ⟨pr3, pr863, pr592129, pr99534401, trivial⟩ (by decide +kernel)⟩
theorem pr5711 : Nat.Prime 5711 := by norm_num
theorem pr3823 : Nat.Prime 3823 := by norm_num
theorem pr38231 : Nat.Prime 38231 := 
  lucas 13 [2, 5, 3823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr688159 : Nat.Prime 688159 := 
  lucas 3 [2, 3, 3, 38231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr38231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7393 : Nat.Prime 7393 := by norm_num
theorem pr739301 : Nat.Prime 739301 := 
  lucas 2 [2, 2, 5, 5, 7393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item153991985114400889 : Certify.Good 14 153991985114400889 :=
  ⟨13, by decide, by decide, by decide, success [53, 5711, 688159, 739301] ⟨pr53, pr5711, pr688159, pr739301, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr21323 : Nat.Prime 21323 := 
  lucas 5 [2, 7, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2957 : Nat.Prime 2957 := by norm_num
theorem pr2483881 : Nat.Prime 2483881 := 
  lucas 17 [2, 2, 2, 3, 5, 7, 2957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr2957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr114258527 : Nat.Prime 114258527 := 
  lucas 5 [2, 23, 2483881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr2483881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5038339893285029 : Nat.Prime 5038339893285029 := 
  lucas 3 [2, 2, 11, 47, 21323, 114258527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr47, pr21323, pr114258527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item156188536691836027 : Certify.Good 14 156188536691836027 :=
  ⟨7, by decide, by decide, by decide, success [31, 5038339893285029] ⟨pr31, pr5038339893285029, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr54121 : Nat.Prime 54121 := 
  lucas 13 [2, 2, 2, 3, 5, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31823149 : Nat.Prime 31823149 := 
  lucas 2 [2, 2, 3, 7, 7, 54121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr54121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5155350139 : Nat.Prime 5155350139 := 
  lucas 2 [2, 3, 3, 3, 3, 31823149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr31823149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34973895342977 : Nat.Prime 34973895342977 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 53, 5155350139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr53, pr5155350139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item158886406543152703 : Certify.Good 14 158886406543152703 :=
  ⟨13, by decide, by decide, by decide, success [7, 11, 59, 34973895342977] ⟨pr7, pr11, pr59, pr34973895342977, trivial⟩ (by decide +kernel)⟩
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr9497 : Nat.Prime 9497 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr265364609 : Nat.Prime 265364609 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 577, 3593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr577, pr3593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item159035182183025689 : Certify.Good 14 159035182183025689 :=
  ⟨10, by decide, by decide, by decide, success [3, 5, 7, 601, 9497, 265364609] ⟨pr3, pr5, pr7, pr601, pr9497, pr265364609, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr13309 : Nat.Prime 13309 := 
  lucas 6 [2, 2, 3, 1109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19031 : Nat.Prime 19031 := 
  lucas 11 [2, 5, 11, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1712791 : Nat.Prime 1712791 := 
  lucas 12 [2, 3, 3, 5, 19031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item161320334079064637 : Certify.Good 14 161320334079064637 :=
  ⟨12, by decide, by decide, by decide, success [7, 11, 73, 1259, 13309, 1712791] ⟨pr7, pr11, pr73, pr1259, pr13309, pr1712791, trivial⟩ (by decide +kernel)⟩
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr10987 : Nat.Prime 10987 := 
  lucas 2 [2, 3, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33883909 : Nat.Prime 33883909 := 
  lucas 2 [2, 2, 3, 257, 10987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr257, pr10987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr10321489 : Nat.Prime 10321489 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 229, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr229, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227072759 : Nat.Prime 227072759 := 
  lucas 11 [2, 11, 10321489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr10321489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item161576366749033583 : Certify.Good 14 161576366749033583 :=
  ⟨5, by decide, by decide, by decide, success [3, 7, 33883909, 227072759] ⟨pr3, pr7, pr33883909, pr227072759, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr14431 : Nat.Prime 14431 := 
  lucas 3 [2, 3, 5, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86587 : Nat.Prime 86587 := 
  lucas 3 [2, 3, 14431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr519523 : Nat.Prime 519523 := 
  lucas 3 [2, 3, 86587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr86587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr2055103 : Nat.Prime 2055103 := 
  lucas 5 [2, 3, 7, 167, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr167, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr666228124142257 : Nat.Prime 666228124142257 := 
  lucas 7 [2, 2, 2, 2, 3, 13, 519523, 2055103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr519523, pr2055103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr162559662290710709 : Nat.Prime 162559662290710709 := 
  lucas 2 [2, 2, 61, 666228124142257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr666228124142257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item162559662290711221 : Certify.Good 14 162559662290711221 :=
  ⟨9, by decide, by decide, by decide, success [162559662290710709] ⟨pr162559662290710709, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr14747 : Nat.Prime 14747 := 
  lucas 2 [2, 73, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2506991 : Nat.Prime 2506991 := 
  lucas 7 [2, 5, 17, 14747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr14747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12277 : Nat.Prime 12277 := 
  lucas 2 [2, 2, 3, 3, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr297934219947761 : Nat.Prime 297934219947761 := 
  lucas 3 [2, 2, 2, 2, 5, 11, 11, 12277, 2506991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr11, pr12277, pr2506991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr595868439895523 : Nat.Prime 595868439895523 := 
  lucas 2 [2, 297934219947761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr297934219947761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item162672084091478803 : Certify.Good 14 162672084091478803 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 13, 595868439895523] ⟨pr3, pr7, pr13, pr595868439895523, trivial⟩ (by decide +kernel)⟩
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr82171 : Nat.Prime 82171 := 
  lucas 2 [2, 3, 3, 5, 11, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr986053 : Nat.Prime 986053 := 
  lucas 2 [2, 2, 3, 82171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr82171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr1086435167507 : Nat.Prime 1086435167507 := 
  lucas 2 [2, 13, 31, 1367, 986053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr1367, pr986053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item165067527175176557 : Certify.Good 14 165067527175176557 :=
  ⟨9, by decide, by decide, by decide, success [3, 5, 7, 1447, 1086435167507] ⟨pr3, pr5, pr7, pr1447, pr1086435167507, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr173839 : Nat.Prime 173839 := 
  lucas 6 [2, 3, 7, 4139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr4139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2683 : Nat.Prime 2683 := by norm_num
theorem pr42929 : Nat.Prime 42929 := 
  lucas 3 [2, 2, 2, 2, 2683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13737281 : Nat.Prime 13737281 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 42929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr42929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item166284063677370937 : Certify.Good 14 166284063677370937 :=
  ⟨3, by decide, by decide, by decide, success [179, 389, 173839, 13737281] ⟨pr179, pr389, pr173839, pr13737281, trivial⟩ (by decide +kernel)⟩
theorem pr5119 : Nat.Prime 5119 := by norm_num
theorem pr7064221 : Nat.Prime 7064221 := 
  lucas 2 [2, 2, 3, 5, 23, 5119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr5119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr968689 : Nat.Prime 968689 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 7, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr7873504193 : Nat.Prime 7873504193 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 127, 968689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr127, pr968689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item166860520991335991 : Certify.Good 14 166860520991335991 :=
  ⟨5, by decide, by decide, by decide, success [3, 7064221, 7873504193] ⟨pr3, pr7064221, pr7873504193, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr55903 : Nat.Prime 55903 := 
  lucas 11 [2, 3, 7, 11, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10286153 : Nat.Prime 10286153 := 
  lucas 3 [2, 2, 2, 23, 55903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr55903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr23767 : Nat.Prime 23767 := 
  lucas 3 [2, 3, 17, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr488941996703 : Nat.Prime 488941996703 := 
  lucas 5 [2, 23767, 10286153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23767, pr10286153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55913450974968269 : Nat.Prime 55913450974968269 := 
  lucas 3 [2, 2, 11, 23, 113, 488941996703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr23, pr113, pr488941996703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item167740352924904839 : Certify.Good 14 167740352924904839 :=
  ⟨5, by decide, by decide, by decide, success [3, 55913450974968269] ⟨pr3, pr55913450974968269, trivial⟩ (by decide +kernel)⟩
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr3783649 : Nat.Prime 3783649 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 11, 3583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr3583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr23057 : Nat.Prime 23057 := 
  lucas 5 [2, 2, 2, 2, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr331859419353373 : Nat.Prime 331859419353373 := 
  lucas 5 [2, 2, 3, 317, 23057, 3783649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr317, pr23057, pr3783649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item169580163289577699 : Certify.Good 14 169580163289577699 :=
  ⟨12, by decide, by decide, by decide, success [7, 73, 331859419353373] ⟨pr7, pr73, pr331859419353373, trivial⟩ (by decide +kernel)⟩
theorem pr8429 : Nat.Prime 8429 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr57575393 : Nat.Prime 57575393 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 7, 73, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr7, pr73, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr575178176071 : Nat.Prime 575178176071 := 
  lucas 3 [2, 3, 3, 3, 5, 37, 57575393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr37, pr57575393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item169686189613587089 : Certify.Good 14 169686189613587089 :=
  ⟨10, by decide, by decide, by decide, success [5, 7, 8429, 575178176071] ⟨pr5, pr7, pr8429, pr575178176071, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr10529 : Nat.Prime 10529 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr339649 : Nat.Prime 339649 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 29, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr29, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125670131 : Nat.Prime 125670131 := 
  lucas 10 [2, 5, 37, 339649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr339649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item170265583359786037 : Certify.Good 14 170265583359786037 :=
  ⟨4, by decide, by decide, by decide, success [3, 59, 727, 10529, 125670131] ⟨pr3, pr59, pr727, pr10529, pr125670131, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr431078101 : Nat.Prime 431078101 := 
  lucas 2 [2, 2, 3, 5, 5, 41, 101, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, pr101, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr382797353689 : Nat.Prime 382797353689 := 
  lucas 19 [2, 2, 2, 3, 37, 431078101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr37, pr431078101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item170268645718220953 : Certify.Good 14 170268645718220953 :=
  ⟨6, by decide, by decide, by decide, success [3, 7, 59, 359, 382797353689] ⟨pr3, pr7, pr59, pr359, pr382797353689, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr22571 : Nat.Prime 22571 := 
  lucas 6 [2, 5, 37, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr106534993 : Nat.Prime 106534993 := 
  lucas 5 [2, 2, 2, 2, 3, 1117, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1117, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3835259749 : Nat.Prime 3835259749 := 
  lucas 2 [2, 2, 3, 3, 106534993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr106534993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item170274629212133609 : Certify.Good 14 170274629212133609 :=
  ⟨4, by decide, by decide, by decide, success [7, 281, 22571, 3835259749] ⟨pr7, pr281, pr22571, pr3835259749, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [151768028667983989, 152066283793775887, 152155356195257167, 152156921372956559, 152588424598668389, 153991985114400889, 156188536691836027, 158886406543152703, 159035182183025689, 161320334079064637, 161576366749033583, 162559662290711221, 162672084091478803, 165067527175176557, 166284063677370937, 166860520991335991, 167740352924904839, 169580163289577699, 169686189613587089, 170265583359786037, 170268645718220953, 170274629212133609]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item151768028667983989 (
  cons item152066283793775887 (
  cons item152155356195257167 (
  cons item152156921372956559 (
  cons item152588424598668389 (
  cons item153991985114400889 (
  cons item156188536691836027 (
  cons item158886406543152703 (
  cons item159035182183025689 (
  cons item161320334079064637 (
  cons item161576366749033583 (
  cons item162559662290711221 (
  cons item162672084091478803 (
  cons item165067527175176557 (
  cons item166284063677370937 (
  cons item166860520991335991 (
  cons item167740352924904839 (
  cons item169580163289577699 (
  cons item169686189613587089 (
  cons item170265583359786037 (
  cons item170268645718220953 (
  cons item170274629212133609 (nil))))))))))))))))))))))
end Sieve.Rem14b12
