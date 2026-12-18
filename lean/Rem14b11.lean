import Basic
namespace Sieve.Rem14b11
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr2243251 : Nat.Prime 2243251 := 
  lucas 26 [2, 3, 3, 5, 5, 5, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr18287 : Nat.Prime 18287 := 
  lucas 5 [2, 41, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr914351 : Nat.Prime 914351 := 
  lucas 7 [2, 5, 5, 18287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr18287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1828703 : Nat.Prime 1828703 := 
  lucas 5 [2, 914351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr914351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20158406541588043 : Nat.Prime 20158406541588043 := 
  lucas 2 [2, 3, 3, 3, 7, 13, 1828703, 2243251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr13, pr1828703, pr2243251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item141108845791116557 : Certify.Good 14 141108845791116557 :=
  ⟨8, by decide, by decide, by decide, success [7, 20158406541588043] ⟨pr7, pr20158406541588043, trivial⟩ (by decide +kernel)⟩
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr27883 : Nat.Prime 27883 := 
  lucas 3 [2, 3, 3, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr446129 : Nat.Prime 446129 := 
  lucas 3 [2, 2, 2, 2, 27883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr27883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr15081896701 : Nat.Prime 15081896701 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 13, 641, 2011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr13, pr641, pr2011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item141297901359729041 : Certify.Good 14 141297901359729041 :=
  ⟨5, by decide, by decide, by decide, success [3, 7, 446129, 15081896701] ⟨pr3, pr7, pr446129, pr15081896701, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr895901 : Nat.Prime 895901 := 
  lucas 2 [2, 2, 5, 5, 17, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr17, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr32611 : Nat.Prime 32611 := 
  lucas 3 [2, 3, 5, 1087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr52607673869 : Nat.Prime 52607673869 := 
  lucas 2 [2, 2, 43, 83, 113, 32611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr83, pr113, pr32611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item141393802880732971 : Certify.Good 14 141393802880732971 :=
  ⟨6, by decide, by decide, by decide, success [3, 895901, 52607673869] ⟨pr3, pr895901, pr52607673869, trivial⟩ (by decide +kernel)⟩
theorem pr6841 : Nat.Prime 6841 := by norm_num
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr11807 : Nat.Prime 11807 := 
  lucas 5 [2, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr5101 : Nat.Prime 5101 := by norm_num
theorem pr3978781 : Nat.Prime 3978781 := 
  lucas 6 [2, 2, 3, 5, 13, 5101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr5101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr350132729 : Nat.Prime 350132729 := 
  lucas 3 [2, 2, 2, 11, 3978781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr3978781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item141404055976219117 : Certify.Good 14 141404055976219117 :=
  ⟨1, by decide, by decide, by decide, success [5, 6841, 11807, 350132729] ⟨pr5, pr6841, pr11807, pr350132729, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr21757 : Nat.Prime 21757 := 
  lucas 5 [2, 2, 3, 7, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr103476293 : Nat.Prime 103476293 := 
  lucas 2 [2, 2, 29, 41, 21757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr41, pr21757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3319 : Nat.Prime 3319 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr457995449 : Nat.Prime 457995449 := 
  lucas 3 [2, 2, 2, 47, 367, 3319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr367, pr3319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item142175013820172183 : Certify.Good 14 142175013820172183 :=
  ⟨9, by decide, by decide, by decide, success [3, 103476293, 457995449] ⟨pr3, pr103476293, pr457995449, trivial⟩ (by decide +kernel)⟩
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr1290581 : Nat.Prime 1290581 := 
  lucas 2 [2, 2, 5, 173, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr173, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr27947 : Nat.Prime 27947 := 
  lucas 2 [2, 89, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4583309 : Nat.Prime 4583309 := 
  lucas 2 [2, 2, 41, 27947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr27947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36666473 : Nat.Prime 36666473 := 
  lucas 3 [2, 2, 2, 4583309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4583309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item142483691759738071 : Certify.Good 14 142483691759738071 :=
  ⟨7, by decide, by decide, by decide, success [3011, 1290581, 36666473] ⟨pr3011, pr1290581, pr36666473, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr635287 : Nat.Prime 635287 := 
  lucas 5 [2, 3, 113, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr113, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13841 : Nat.Prime 13841 := 
  lucas 6 [2, 2, 2, 2, 5, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr577751023 : Nat.Prime 577751023 := 
  lucas 3 [2, 3, 3, 3, 773, 13841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr773, pr13841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3466506139 : Nat.Prime 3466506139 := 
  lucas 2 [2, 3, 577751023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr577751023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item143144708559248173 : Certify.Good 14 143144708559248173 :=
  ⟨7, by decide, by decide, by decide, success [5, 13, 635287, 3466506139] ⟨pr5, pr13, pr635287, pr3466506139, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr150061 : Nat.Prime 150061 := 
  lucas 6 [2, 2, 3, 5, 41, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr41, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr34261 : Nat.Prime 34261 := 
  lucas 2 [2, 2, 3, 5, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4453931 : Nat.Prime 4453931 := 
  lucas 2 [2, 5, 13, 34261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr34261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5344717201 : Nat.Prime 5344717201 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 4453931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr4453931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32068303207 : Nat.Prime 32068303207 := 
  lucas 3 [2, 3, 5344717201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5344717201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr320683032071 : Nat.Prime 320683032071 := 
  lucas 41 [2, 5, 32068303207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr32068303207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item144366049426821041 : Certify.Good 14 144366049426821041 :=
  ⟨11, by decide, by decide, by decide, success [3, 150061, 320683032071] ⟨pr3, pr150061, pr320683032071, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr10831 : Nat.Prime 10831 := 
  lucas 7 [2, 3, 5, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr4783 : Nat.Prime 4783 := by norm_num
theorem pr73203480191 : Nat.Prime 73203480191 := 
  lucas 14 [2, 5, 17, 197, 457, 4783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr197, pr457, pr4783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item145094641592617991 : Certify.Good 14 145094641592617991 :=
  ⟨11, by decide, by decide, by decide, success [3, 61, 10831, 73203480191] ⟨pr3, pr61, pr10831, pr73203480191, trivial⟩ (by decide +kernel)⟩
theorem pr38557 : Nat.Prime 38557 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr188273 : Nat.Prime 188273 := 
  lucas 3 [2, 2, 2, 2, 7, 41, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr41, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376547 : Nat.Prime 376547 := 
  lucas 2 [2, 188273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr188273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr326089703 : Nat.Prime 326089703 := 
  lucas 5 [2, 433, 376547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr433, pr376547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3772857863711 : Nat.Prime 3772857863711 := 
  lucas 17 [2, 5, 13, 89, 326089703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr89, pr326089703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item145470080651105155 : Certify.Good 14 145470080651105155 :=
  ⟨7, by decide, by decide, by decide, success [38557, 3772857863711] ⟨pr38557, pr3772857863711, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr69661 : Nat.Prime 69661 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr234527 : Nat.Prime 234527 := 
  lucas 5 [2, 149, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr149, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item145666725398122189 : Certify.Good 14 145666725398122189 :=
  ⟨4, by decide, by decide, by decide, success [3, 7, 67, 6337, 69661, 234527] ⟨pr3, pr7, pr67, pr6337, pr69661, pr234527, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr27697 : Nat.Prime 27697 := 
  lucas 5 [2, 2, 2, 2, 3, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr132287 : Nat.Prime 132287 := 
  lucas 5 [2, 7, 11, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4762333 : Nat.Prime 4762333 := 
  lucas 2 [2, 2, 3, 3, 132287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr132287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161919323 : Nat.Prime 161919323 := 
  lucas 2 [2, 17, 4762333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr4762333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6800611567 : Nat.Prime 6800611567 := 
  lucas 3 [2, 3, 7, 161919323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr161919323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item146353030469821631 : Certify.Good 14 146353030469821631 :=
  ⟨3, by decide, by decide, by decide, success [3, 7, 37, 27697, 6800611567] ⟨pr3, pr7, pr37, pr27697, pr6800611567, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr6271 : Nat.Prime 6271 := by norm_num
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr22637 : Nat.Prime 22637 := 
  lucas 2 [2, 2, 5659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item146443480630263821 : Certify.Good 14 146443480630263821 :=
  ⟨4, by decide, by decide, by decide, success [5, 229, 311, 2897, 6271, 22637] ⟨pr5, pr229, pr311, pr2897, pr6271, pr22637, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr501121 : Nat.Prime 501121 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr10159231044211 : Nat.Prime 10159231044211 := 
  lucas 2 [2, 3, 5, 17, 127, 313, 501121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr127, pr313, pr501121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item146872003206158939 : Certify.Good 14 146872003206158939 :=
  ⟨9, by decide, by decide, by decide, success [3, 61, 79, 10159231044211] ⟨pr3, pr61, pr79, pr10159231044211, trivial⟩ (by decide +kernel)⟩
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr38567 : Nat.Prime 38567 := 
  lucas 5 [2, 11, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1157011 : Nat.Prime 1157011 := 
  lucas 2 [2, 3, 5, 38567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr38567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1873 : Nat.Prime 1873 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr4273 : Nat.Prime 4273 := by norm_num
theorem pr3105291653 : Nat.Prime 3105291653 := 
  lucas 2 [2, 2, 97, 1873, 4273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr1873, pr4273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item147307120629900599 : Certify.Good 14 147307120629900599 :=
  ⟨12, by decide, by decide, by decide, success [41, 1157011, 3105291653] ⟨pr41, pr1157011, pr3105291653, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr18899 : Nat.Prime 18899 := 
  lucas 2 [2, 11, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9127 : Nat.Prime 9127 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr151855027 : Nat.Prime 151855027 := 
  lucas 2 [2, 3, 47, 59, 9127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr59, pr9127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item147320995334629421 : Certify.Good 14 147320995334629421 :=
  ⟨9, by decide, by decide, by decide, success [3, 71, 241, 18899, 151855027] ⟨pr3, pr71, pr241, pr18899, pr151855027, trivial⟩ (by decide +kernel)⟩
theorem pr4549 : Nat.Prime 4549 := by norm_num
theorem pr45491 : Nat.Prime 45491 := 
  lucas 2 [2, 5, 4549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr4549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr545893 : Nat.Prime 545893 := 
  lucas 2 [2, 2, 3, 45491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr45491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr13728353 : Nat.Prime 13728353 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 43, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr43, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item147418640400989171 : Certify.Good 14 147418640400989171 :=
  ⟨9, by decide, by decide, by decide, success [3, 79, 83, 545893, 13728353] ⟨pr3, pr79, pr83, pr545893, pr13728353, trivial⟩ (by decide +kernel)⟩
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr3907 : Nat.Prime 3907 := by norm_num
theorem pr15629 : Nat.Prime 15629 := 
  lucas 2 [2, 2, 3907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr312581 : Nat.Prime 312581 := 
  lucas 3 [2, 2, 5, 15629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr15629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr831253 : Nat.Prime 831253 := 
  lucas 2 [2, 2, 3, 53, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr53, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1559003363959 : Nat.Prime 1559003363959 := 
  lucas 6 [2, 3, 312581, 831253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr312581, pr831253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item148864554214354057 : Certify.Good 14 148864554214354057 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 4547, 1559003363959] ⟨pr3, pr7, pr4547, pr1559003363959, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr2647 : Nat.Prime 2647 := by norm_num
theorem pr13477068151 : Nat.Prime 13477068151 := 
  lucas 7 [2, 3, 5, 5, 7, 13, 373, 2647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr13, pr373, pr2647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item148984958765928107 : Certify.Good 14 148984958765928107 :=
  ⟨8, by decide, by decide, by decide, success [7, 739, 2137, 13477068151] ⟨pr7, pr739, pr2137, pr13477068151, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr12269 : Nat.Prime 12269 := 
  lucas 2 [2, 2, 3067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461727619921 : Nat.Prime 461727619921 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 5, 7, 19, 131, 12269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr7, pr19, pr131, pr12269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item150032387634270041 : Certify.Good 14 150032387634270041 :=
  ⟨6, by decide, by decide, by decide, success [293, 1109, 461727619921] ⟨pr293, pr1109, pr461727619921, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr98731 : Nat.Prime 98731 := 
  lucas 2 [2, 3, 3, 5, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3949241 : Nat.Prime 3949241 := 
  lucas 3 [2, 2, 2, 5, 98731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr98731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr3469 : Nat.Prime 3469 := by norm_num
theorem pr13877 : Nat.Prime 13877 := 
  lucas 2 [2, 2, 3469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17818069 : Nat.Prime 17818069 := 
  lucas 6 [2, 2, 3, 107, 13877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr107, pr13877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item150516828231610439 : Certify.Good 14 150516828231610439 :=
  ⟨3, by decide, by decide, by decide, success [3, 23, 31, 3949241, 17818069] ⟨pr3, pr23, pr31, pr3949241, pr17818069, trivial⟩ (by decide +kernel)⟩
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr3121 : Nat.Prime 3121 := by norm_num
theorem pr360887473 : Nat.Prime 360887473 := 
  lucas 10 [2, 2, 2, 2, 3, 3, 11, 73, 3121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr73, pr3121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr212424140807369 : Nat.Prime 212424140807369 := 
  lucas 3 [2, 2, 2, 7, 23, 457, 360887473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr23, pr457, pr360887473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item150608715832424749 : Certify.Good 14 150608715832424749 :=
  ⟨7, by decide, by decide, by decide, success [709, 212424140807369] ⟨pr709, pr212424140807369, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [141108845791116557, 141297901359729041, 141393802880732971, 141404055976219117, 142175013820172183, 142483691759738071, 143144708559248173, 144366049426821041, 145094641592617991, 145470080651105155, 145666725398122189, 146353030469821631, 146443480630263821, 146872003206158939, 147307120629900599, 147320995334629421, 147418640400989171, 148864554214354057, 148984958765928107, 150032387634270041, 150516828231610439, 150608715832424749]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item141108845791116557 (
  cons item141297901359729041 (
  cons item141393802880732971 (
  cons item141404055976219117 (
  cons item142175013820172183 (
  cons item142483691759738071 (
  cons item143144708559248173 (
  cons item144366049426821041 (
  cons item145094641592617991 (
  cons item145470080651105155 (
  cons item145666725398122189 (
  cons item146353030469821631 (
  cons item146443480630263821 (
  cons item146872003206158939 (
  cons item147307120629900599 (
  cons item147320995334629421 (
  cons item147418640400989171 (
  cons item148864554214354057 (
  cons item148984958765928107 (
  cons item150032387634270041 (
  cons item150516828231610439 (
  cons item150608715832424749 (nil))))))))))))))))))))))
end Sieve.Rem14b11
