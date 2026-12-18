import Extra
namespace Sieve.Check15b26
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr3167 : Nat.Prime 3167 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr92461 : Nat.Prime 92461 := 
  lucas 2 [2, 2, 3, 5, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr34763 : Nat.Prime 34763 := 
  lucas 2 [2, 7, 13, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19285330459 : Nat.Prime 19285330459 := 
  lucas 3 [2, 3, 34763, 92461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr34763, pr92461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61558774825129 : Nat.Prime 61558774825129 := 
  lucas 17 [2, 2, 2, 3, 7, 19, 19285330459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr19, pr19285330459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item584869919613551653 : Extra.Classified 584869919613551653 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 3167, 61558774825129] ⟨pr3, pr3167, pr61558774825129, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr14411 : Nat.Prime 14411 := 
  lucas 2 [2, 5, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr16111499 : Nat.Prime 16111499 := 
  lucas 2 [2, 13, 43, 14411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr43, pr14411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32222999 : Nat.Prime 32222999 := 
  lucas 7 [2, 16111499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr16111499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64445999 : Nat.Prime 64445999 := 
  lucas 7 [2, 32222999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32222999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr312176419157 : Nat.Prime 312176419157 := 
  lucas 2 [2, 2, 7, 173, 64445999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr173, pr64445999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item585266165400609533 : Extra.Classified 585266165400609533 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 227, 2753, 312176419157] ⟨pr3, pr227, pr2753, pr312176419157, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr160903 : Nat.Prime 160903 := 
  lucas 5 [2, 3, 3, 7, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2574449 : Nat.Prime 2574449 := 
  lucas 3 [2, 2, 2, 2, 160903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr160903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item585337773168502537 : Extra.Classified 585337773168502537 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 13, 23, 61, 277, 2143, 2574449] ⟨pr3, pr7, pr13, pr23, pr61, pr277, pr2143, pr2574449, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr3793 : Nat.Prime 3793 := by norm_num
theorem pr60689 : Nat.Prime 60689 := 
  lucas 3 [2, 2, 2, 2, 3793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr121379 : Nat.Prime 121379 := 
  lucas 2 [2, 60689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr60689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9710321 : Nat.Prime 9710321 := 
  lucas 3 [2, 2, 2, 2, 5, 121379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr121379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr14347 : Nat.Prime 14347 := 
  lucas 3 [2, 3, 3, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86083 : Nat.Prime 86083 := 
  lucas 2 [2, 3, 14347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr58708607 : Nat.Prime 58708607 := 
  lucas 5 [2, 11, 31, 86083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr31, pr86083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2280317677731389 : Nat.Prime 2280317677731389 := 
  lucas 2 [2, 2, 9710321, 58708607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9710321, pr58708607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item586041643176967037 : Extra.Classified 586041643176967037 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [257, 2280317677731389] ⟨pr257, pr2280317677731389, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr76865636227 : Nat.Prime 76865636227 := 
  lucas 5 [2, 3, 89, 191, 283, 2663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr191, pr283, pr2663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr722229517988893 : Nat.Prime 722229517988893 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 29, 76865636227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr29, pr76865636227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item588617057160947803 : Extra.Classified 588617057160947803 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 163, 722229517988893] ⟨pr5, pr163, pr722229517988893, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr6337 : Nat.Prime 6337 := by norm_num
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr25690199 : Nat.Prime 25690199 := 
  lucas 13 [2, 2027, 6337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2027, pr6337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3134204279 : Nat.Prime 3134204279 := 
  lucas 13 [2, 61, 25690199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr61, pr25690199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item589313658320263109 : Extra.Classified 589313658320263109 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 31, 37, 53, 1031, 3134204279] ⟨pr3, pr31, pr37, pr53, pr1031, pr3134204279, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr47436251 : Nat.Prime 47436251 := 
  lucas 6 [2, 5, 5, 5, 5, 137, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr137, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr948725021 : Nat.Prime 948725021 := 
  lucas 2 [2, 2, 5, 47436251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr47436251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr1113787 : Nat.Prime 1113787 := 
  lucas 2 [2, 3, 3, 43, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19020196709361487 : Nat.Prime 19020196709361487 := 
  lucas 3 [2, 3, 3, 1113787, 948725021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1113787, pr948725021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item589626097990207121 : Extra.Classified 589626097990207121 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [31, 19020196709361487] ⟨pr31, pr19020196709361487, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1163137 : Nat.Prime 1163137 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 13, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39546659 : Nat.Prime 39546659 := 
  lucas 2 [2, 17, 1163137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1163137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr5261 : Nat.Prime 5261 := by norm_num
theorem pr34696079517205237 : Nat.Prime 34696079517205237 := 
  lucas 2 [2, 2, 3, 13, 1069, 5261, 39546659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1069, pr5261, pr39546659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item589833351792489037 : Extra.Classified 589833351792489037 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [17, 34696079517205237] ⟨pr17, pr34696079517205237, trivial⟩ (by decide +kernel)⟩
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr60811 : Nat.Prime 60811 := 
  lucas 2 [2, 3, 5, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34175783 : Nat.Prime 34175783 := 
  lucas 5 [2, 281, 60811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr281, pr60811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16301 : Nat.Prime 16301 := 
  lucas 2 [2, 2, 5, 5, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57640337 : Nat.Prime 57640337 := 
  lucas 3 [2, 2, 2, 2, 13, 17, 16301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr17, pr16301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3458420221 : Nat.Prime 3458420221 := 
  lucas 2 [2, 2, 3, 5, 57640337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr57640337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item590971094978541239 : Extra.Classified 590971094978541239 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 34175783, 3458420221] ⟨pr5, pr34175783, pr3458420221, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr55681 : Nat.Prime 55681 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr556811 : Nat.Prime 556811 := 
  lucas 10 [2, 5, 55681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr55681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1822501 : Nat.Prime 1822501 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, pr5, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr2675431469 : Nat.Prime 2675431469 := 
  lucas 2 [2, 2, 367, 1822501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr367, pr1822501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item591414739659103907 : Extra.Classified 591414739659103907 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [397, 556811, 2675431469] ⟨pr397, pr556811, pr2675431469, trivial⟩ (by decide +kernel)⟩
theorem pr2003 : Nat.Prime 2003 := by norm_num
theorem pr8556817 : Nat.Prime 8556817 := 
  lucas 5 [2, 2, 2, 2, 3, 89, 2003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr89, pr2003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8713 : Nat.Prime 8713 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr6286220389 : Nat.Prime 6286220389 := 
  lucas 2 [2, 2, 3, 3, 7, 7, 409, 8713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr409, pr8713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item591690412393761991 : Extra.Classified 591690412393761991 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 8556817, 6286220389] ⟨pr11, pr8556817, pr6286220389, trivial⟩ (by decide +kernel)⟩
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr22573 : Nat.Prime 22573 := 
  lucas 6 [2, 2, 3, 3, 3, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr780371 : Nat.Prime 780371 := 
  lucas 2 [2, 5, 73, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1560743 : Nat.Prime 1560743 := 
  lucas 5 [2, 780371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr780371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3121487 : Nat.Prime 3121487 := 
  lucas 5 [2, 1560743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1560743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140922652103 : Nat.Prime 140922652103 := 
  lucas 5 [2, 22573, 3121487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22573, pr3121487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item591864005943087959 : Extra.Classified 591864005943087959 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 173, 2207, 140922652103] ⟨pr11, pr173, pr2207, pr140922652103, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr390289 : Nat.Prime 390289 := 
  lucas 17 [2, 2, 2, 2, 3, 47, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr47, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7247 : Nat.Prime 7247 := by norm_num
theorem pr203646555577 : Nat.Prime 203646555577 := 
  lucas 5 [2, 2, 2, 3, 3, 7247, 390289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7247, pr390289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item593447853132824771 : Extra.Classified 593447853132824771 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 193, 719, 203646555577] ⟨pr3, pr7, pr193, pr719, pr203646555577, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr723857 : Nat.Prime 723857 := 
  lucas 3 [2, 2, 2, 2, 7, 23, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr23, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3679262343307 : Nat.Prime 3679262343307 := 
  lucas 3 [2, 3, 3, 3, 11, 43, 199, 723857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr43, pr199, pr723857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463587055256683 : Nat.Prime 463587055256683 := 
  lucas 2 [2, 3, 3, 7, 3679262343307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr3679262343307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item593855017783810931 : Extra.Classified 593855017783810931 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 61, 463587055256683] ⟨pr3, pr7, pr61, pr463587055256683, trivial⟩ (by decide +kernel)⟩
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr10631 : Nat.Prime 10631 := 
  lucas 11 [2, 5, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85049 : Nat.Prime 85049 := 
  lucas 3 [2, 2, 2, 10631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1020589 : Nat.Prime 1020589 := 
  lucas 6 [2, 2, 3, 85049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr85049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21001 : Nat.Prime 21001 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr116584363373 : Nat.Prime 116584363373 := 
  lucas 2 [2, 2, 23, 83, 727, 21001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr83, pr727, pr21001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item594923594152434509 : Extra.Classified 594923594152434509 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 1020589, 116584363373] ⟨pr5, pr1020589, pr116584363373, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr1128161 : Nat.Prime 1128161 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 11, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr11, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3733 : Nat.Prime 3733 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr236362017429613 : Nat.Prime 236362017429613 := 
  lucas 2 [2, 2, 3, 3, 1559, 3733, 1128161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1559, pr3733, pr1128161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr198544094640874921 : Nat.Prime 198544094640874921 := 
  lucas 43 [2, 2, 2, 3, 5, 7, 236362017429613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr236362017429613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item595632283922624771 : Extra.Classified 595632283922624771 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 198544094640874921] ⟨pr3, pr198544094640874921, trivial⟩ (by decide +kernel)⟩
theorem pr2969 : Nat.Prime 2969 := by norm_num
theorem pr37633 : Nat.Prime 37633 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr124529 : Nat.Prime 124529 := 
  lucas 3 [2, 2, 2, 2, 43, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr43, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249059 : Nat.Prime 249059 := 
  lucas 2 [2, 124529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr124529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr498119 : Nat.Prime 498119 := 
  lucas 13 [2, 249059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr249059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44830711 : Nat.Prime 44830711 := 
  lucas 6 [2, 3, 3, 5, 498119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr498119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item596075986412979689 : Extra.Classified 596075986412979689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 17, 2969, 37633, 44830711] ⟨pr7, pr17, pr2969, pr37633, pr44830711, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr9203371 : Nat.Prime 9203371 := 
  lucas 2 [2, 3, 5, 11, 167, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr167, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr71353 : Nat.Prime 71353 := 
  lucas 5 [2, 2, 2, 3, 3, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32491 : Nat.Prime 32491 := 
  lucas 2 [2, 3, 3, 5, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9273321293 : Nat.Prime 9273321293 := 
  lucas 2 [2, 2, 32491, 71353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr32491, pr71353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item597420713831751049 : Extra.Classified 597420713831751049 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 9203371, 9273321293] ⟨pr7, pr9203371, pr9273321293, trivial⟩ (by decide +kernel)⟩
theorem pr7549 : Nat.Prime 7549 := by norm_num
theorem pr48247 : Nat.Prime 48247 := 
  lucas 3 [2, 3, 11, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr7404853067 : Nat.Prime 7404853067 := 
  lucas 2 [2, 13, 5903, 48247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr5903, pr48247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item597842326910766233 : Extra.Classified 597842326910766233 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 23, 31, 7549, 7404853067] ⟨pr3, pr5, pr23, pr31, pr7549, pr7404853067, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr5651 : Nat.Prime 5651 := by norm_num
theorem pr169531 : Nat.Prime 169531 := 
  lucas 3 [2, 3, 5, 5651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr149411 : Nat.Prime 149411 := 
  lucas 2 [2, 5, 67, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr67, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr455936332339 : Nat.Prime 455936332339 := 
  lucas 2 [2, 3, 3, 149411, 169531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr149411, pr169531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item598395007187317631 : Extra.Classified 598395007187317631 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [29, 167, 271, 455936332339] ⟨pr29, pr167, pr271, pr455936332339, trivial⟩ (by decide +kernel)⟩
theorem pr5581 : Nat.Prime 5581 := by norm_num
theorem pr33487 : Nat.Prime 33487 := 
  lucas 6 [2, 3, 5581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr195709 : Nat.Prime 195709 := 
  lucas 6 [2, 2, 3, 47, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1657655231 : Nat.Prime 1657655231 := 
  lucas 7 [2, 5, 7, 11, 11, 195709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr11, pr195709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19891862773 : Nat.Prime 19891862773 := 
  lucas 2 [2, 2, 3, 1657655231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1657655231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item598840809002826457 : Extra.Classified 598840809002826457 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [29, 31, 33487, 19891862773] ⟨pr29, pr31, pr33487, pr19891862773, trivial⟩ (by decide +kernel)⟩
theorem pr174571 : Nat.Prime 174571 := 
  lucas 2 [2, 3, 5, 11, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr139439 : Nat.Prime 139439 := 
  lucas 11 [2, 13, 31, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr31, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr552271424618273 : Nat.Prime 552271424618273 := 
  lucas 3 [2, 2, 2, 2, 2, 709, 139439, 174571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr709, pr139439, pr174571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item599214495710842589 : Extra.Classified 599214495710842589 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 31, 552271424618273] ⟨pr5, pr7, pr31, pr552271424618273, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr521051 : Nat.Prime 521051 := 
  lucas 2 [2, 5, 5, 17, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1042103 : Nat.Prime 1042103 := 
  lucas 5 [2, 521051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr521051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31263091 : Nat.Prime 31263091 := 
  lucas 3 [2, 3, 5, 1042103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1042103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr119112376711 : Nat.Prime 119112376711 := 
  lucas 3 [2, 3, 5, 127, 31263091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr127, pr31263091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr39985071962869013 : Nat.Prime 39985071962869013 := 
  lucas 2 [2, 2, 7, 19, 631, 119112376711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr631, pr119112376711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item599776079443039291 : Extra.Classified 599776079443039291 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5, 39985071962869013] ⟨pr3, pr5, pr39985071962869013, trivial⟩ (by decide +kernel)⟩
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr53507 : Nat.Prime 53507 := 
  lucas 2 [2, 31, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5701 : Nat.Prime 5701 := by norm_num
theorem pr1073646527 : Nat.Prime 1073646527 := 
  lucas 5 [2, 17, 29, 191, 5701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr29, pr191, pr5701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118101117971 : Nat.Prime 118101117971 := 
  lucas 2 [2, 5, 11, 1073646527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr1073646527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item600327469331066407 : Extra.Classified 600327469331066407 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 19, 53507, 118101117971] ⟨pr5, pr19, pr53507, pr118101117971, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [584869919613551653, 585266165400609533, 585337773168502537, 586041643176967037, 588617057160947803, 589313658320263109, 589626097990207121, 589833351792489037, 590971094978541239, 591414739659103907, 591690412393761991, 591864005943087959, 593447853132824771, 593855017783810931, 594923594152434509, 595632283922624771, 596075986412979689, 597420713831751049, 597842326910766233, 598395007187317631, 598840809002826457, 599214495710842589, 599776079443039291, 600327469331066407]
theorem checked : Safe Extra.Classified entries :=
  cons item584869919613551653 (
  cons item585266165400609533 (
  cons item585337773168502537 (
  cons item586041643176967037 (
  cons item588617057160947803 (
  cons item589313658320263109 (
  cons item589626097990207121 (
  cons item589833351792489037 (
  cons item590971094978541239 (
  cons item591414739659103907 (
  cons item591690412393761991 (
  cons item591864005943087959 (
  cons item593447853132824771 (
  cons item593855017783810931 (
  cons item594923594152434509 (
  cons item595632283922624771 (
  cons item596075986412979689 (
  cons item597420713831751049 (
  cons item597842326910766233 (
  cons item598395007187317631 (
  cons item598840809002826457 (
  cons item599214495710842589 (
  cons item599776079443039291 (
  cons item600327469331066407 (nil))))))))))))))))))))))))
end Sieve.Check15b26
