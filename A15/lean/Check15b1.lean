import Extra
namespace Sieve.Check15b1
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr10939 : Nat.Prime 10939 := 
  lucas 3 [2, 3, 1823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240659 : Nat.Prime 240659 := 
  lucas 2 [2, 11, 10939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr10939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr434717 : Nat.Prime 434717 := 
  lucas 2 [2, 2, 191, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr191, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31010102479 : Nat.Prime 31010102479 := 
  lucas 3 [2, 3, 3, 3, 1321, 434717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1321, pr434717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item231348667827303499 : Extra.Classified 231348667827303499 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 240659, 31010102479] ⟨pr31, pr240659, pr31010102479, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr3491 : Nat.Prime 3491 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr57641 : Nat.Prime 57641 := 
  lucas 3 [2, 2, 2, 5, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr660199 : Nat.Prime 660199 := 
  lucas 3 [2, 3, 7, 11, 1429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr1429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item231820398986663407 : Extra.Classified 231820398986663407 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 349, 3491, 57641, 660199] ⟨pr5, pr349, pr3491, pr57641, pr660199, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr92269 : Nat.Prime 92269 := 
  lucas 10 [2, 2, 3, 3, 11, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr54623249 : Nat.Prime 54623249 := 
  lucas 3 [2, 2, 2, 2, 37, 92269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr92269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr60830093 : Nat.Prime 60830093 := 
  lucas 2 [2, 2, 2141, 7103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2141, pr7103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33227373166321571 : Nat.Prime 33227373166321571 := 
  lucas 6 [2, 5, 54623249, 60830093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr54623249, pr60830093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item232591612164259189 : Extra.Classified 232591612164259189 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 33227373166321571] ⟨pr7, pr33227373166321571, trivial⟩ (by decide +kernel)⟩
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr24251 : Nat.Prime 24251 := 
  lucas 6 [2, 5, 5, 5, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr485021 : Nat.Prime 485021 := 
  lucas 2 [2, 2, 5, 24251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr24251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr178877 : Nat.Prime 178877 := 
  lucas 2 [2, 2, 197, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr197, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179592509 : Nat.Prime 179592509 := 
  lucas 2 [2, 2, 251, 178877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr251, pr178877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item233183132249683457 : Extra.Classified 233183132249683457 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [2677, 485021, 179592509] ⟨pr2677, pr485021, pr179592509, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr13187 : Nat.Prime 13187 := 
  lucas 2 [2, 19, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr201413 : Nat.Prime 201413 := 
  lucas 2 [2, 2, 43, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19388821033 : Nat.Prime 19388821033 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 191, 201413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr191, pr201413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item233436189644464171 : Extra.Classified 233436189644464171 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 83, 13187, 19388821033] ⟨pr11, pr83, pr13187, pr19388821033, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr4177 : Nat.Prime 4177 := by norm_num
theorem pr125311 : Nat.Prime 125311 := 
  lucas 3 [2, 3, 5, 4177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr4177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr12973 : Nat.Prime 12973 := 
  lucas 14 [2, 2, 3, 23, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109780146547 : Nat.Prime 109780146547 := 
  lucas 2 [2, 3, 7, 7, 107, 269, 12973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr107, pr269, pr12973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item233863219047171037 : Extra.Classified 233863219047171037 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [17, 125311, 109780146547] ⟨pr17, pr125311, pr109780146547, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr23321 : Nat.Prime 23321 := 
  lucas 3 [2, 2, 2, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46643 : Nat.Prime 46643 := 
  lucas 2 [2, 23321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93287 : Nat.Prime 93287 := 
  lucas 5 [2, 46643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr46643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6421 : Nat.Prime 6421 := by norm_num
theorem pr141263 : Nat.Prime 141263 := 
  lucas 5 [2, 11, 6421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr6421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31231 : Nat.Prime 31231 := 
  lucas 6 [2, 3, 3, 5, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr312311 : Nat.Prime 312311 := 
  lucas 29 [2, 5, 31231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item234591184770357703 : Extra.Classified 234591184770357703 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 19, 93287, 141263, 312311] ⟨pr3, pr19, pr93287, pr141263, pr312311, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr270701 : Nat.Prime 270701 := 
  lucas 2 [2, 2, 5, 5, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr1708597661 : Nat.Prime 1708597661 := 
  lucas 3 [2, 2, 5, 7, 7, 11, 353, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr11, pr353, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item235422219574053877 : Extra.Classified 235422219574053877 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [509, 270701, 1708597661] ⟨pr509, pr270701, pr1708597661, trivial⟩ (by decide +kernel)⟩
theorem pr10627 : Nat.Prime 10627 := 
  lucas 5 [2, 3, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199151 : Nat.Prime 199151 := 
  lucas 7 [2, 5, 5, 7, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr135017 : Nat.Prime 135017 := 
  lucas 3 [2, 2, 2, 7, 2411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr2411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37264693 : Nat.Prime 37264693 := 
  lucas 2 [2, 2, 3, 23, 135017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr135017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item236598493216376531 : Extra.Classified 236598493216376531 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 10627, 199151, 37264693] ⟨pr3, pr10627, pr199151, pr37264693, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr485729 : Nat.Prime 485729 := 
  lucas 3 [2, 2, 2, 2, 2, 43, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr43, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr305023 : Nat.Prime 305023 := 
  lucas 3 [2, 3, 29, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34162577 : Nat.Prime 34162577 := 
  lucas 5 [2, 2, 2, 2, 7, 305023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr305023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item236743093505960203 : Extra.Classified 236743093505960203 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [11, 1297, 485729, 34162577] ⟨pr11, pr1297, pr485729, pr34162577, trivial⟩ (by decide +kernel)⟩
theorem pr5237 : Nat.Prime 5237 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr15031 : Nat.Prime 15031 := 
  lucas 3 [2, 3, 3, 5, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1142357 : Nat.Prime 1142357 := 
  lucas 2 [2, 2, 19, 15031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr15031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84534419 : Nat.Prime 84534419 := 
  lucas 2 [2, 37, 1142357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr1142357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6470602567937 : Nat.Prime 6470602567937 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 13, 23, 84534419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr23, pr84534419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item237205819538002739 : Extra.Classified 237205819538002739 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 5237, 6470602567937] ⟨pr7, pr5237, pr6470602567937, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr148991 : Nat.Prime 148991 := 
  lucas 13 [2, 5, 47, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1787893 : Nat.Prime 1787893 := 
  lucas 2 [2, 2, 3, 148991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr148991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr6186109781 : Nat.Prime 6186109781 := 
  lucas 2 [2, 2, 5, 173, 1787893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr173, pr1787893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr74233317373 : Nat.Prime 74233317373 := 
  lucas 5 [2, 2, 3, 6186109781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr6186109781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item237839317564003787 : Extra.Classified 237839317564003787 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 47, 733, 74233317373] ⟨pr3, pr31, pr47, pr733, pr74233317373, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr353737 : Nat.Prime 353737 := 
  lucas 5 [2, 2, 2, 3, 3, 17, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr17, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr254690641 : Nat.Prime 254690641 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 353737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr353737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item238223545019312323 : Extra.Classified 238223545019312323 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 233, 283, 2837, 254690641] ⟨pr5, pr233, pr283, pr2837, pr254690641, trivial⟩ (by decide +kernel)⟩
theorem pr34511 : Nat.Prime 34511 := 
  lucas 7 [2, 5, 7, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr67057 : Nat.Prime 67057 := 
  lucas 5 [2, 2, 2, 2, 3, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr34415027 : Nat.Prime 34415027 := 
  lucas 2 [2, 167, 167, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167, pr167, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item238930192542653383 : Extra.Classified 238930192542653383 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 34511, 67057, 34415027] ⟨pr3, pr34511, pr67057, pr34415027, trivial⟩ (by decide +kernel)⟩
theorem pr3793 : Nat.Prime 3793 := by norm_num
theorem pr60689 : Nat.Prime 60689 := 
  lucas 3 [2, 2, 2, 2, 3793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr152819 : Nat.Prime 152819 := 
  lucas 2 [2, 109, 701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr109, pr701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28729973 : Nat.Prime 28729973 := 
  lucas 2 [2, 2, 47, 152819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr152819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2126018003 : Nat.Prime 2126018003 := 
  lucas 2 [2, 37, 28729973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr28729973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item239343056713448381 : Extra.Classified 239343056713448381 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 7, 53, 60689, 2126018003] ⟨pr5, pr7, pr53, pr60689, pr2126018003, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr167873 : Nat.Prime 167873 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 43, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr43, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr335747 : Nat.Prime 335747 := 
  lucas 2 [2, 167873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr167873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr159815573 : Nat.Prime 159815573 := 
  lucas 3 [2, 2, 7, 17, 335747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr17, pr335747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2503 : Nat.Prime 2503 := by norm_num
theorem pr43201984955653 : Nat.Prime 43201984955653 := 
  lucas 5 [2, 2, 3, 3, 3, 2503, 159815573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr2503, pr159815573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1468867488492203 : Nat.Prime 1468867488492203 := 
  lucas 5 [2, 17, 43201984955653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr43201984955653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item239425400624229121 : Extra.Classified 239425400624229121 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [163, 1468867488492203] ⟨pr163, pr1468867488492203, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr233219301589 : Nat.Prime 233219301589 := 
  lucas 10 [2, 2, 3, 3, 7, 13, 149, 167, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr13, pr149, pr167, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item239505261424728349 : Extra.Classified 239505261424728349 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 193, 313, 233219301589] ⟨pr17, pr193, pr313, pr233219301589, trivial⟩ (by decide +kernel)⟩
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr39541 : Nat.Prime 39541 := 
  lucas 2 [2, 2, 3, 5, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17431 : Nat.Prime 17431 := 
  lucas 3 [2, 3, 5, 7, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174311 : Nat.Prime 174311 := 
  lucas 7 [2, 5, 17431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90990343 : Nat.Prime 90990343 := 
  lucas 3 [2, 3, 3, 29, 174311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr174311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr909903431 : Nat.Prime 909903431 := 
  lucas 13 [2, 5, 90990343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr90990343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item240516216113176327 : Extra.Classified 240516216113176327 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 191, 39541, 909903431] ⟨pr5, pr7, pr191, pr39541, pr909903431, trivial⟩ (by decide +kernel)⟩
theorem pr1861 : Nat.Prime 1861 := by norm_num
theorem pr85607 : Nat.Prime 85607 := 
  lucas 5 [2, 23, 1861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3766709 : Nat.Prime 3766709 := 
  lucas 2 [2, 2, 11, 85607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr85607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32251 : Nat.Prime 32251 := 
  lucas 3 [2, 3, 5, 5, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361701723 : Nat.Prime 1361701723 := 
  lucas 2 [2, 3, 31, 227, 32251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr227, pr32251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item241069304360961785 : Extra.Classified 241069304360961785 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [47, 3766709, 1361701723] ⟨pr47, pr3766709, pr1361701723, trivial⟩ (by decide +kernel)⟩
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr1060421 : Nat.Prime 1060421 := 
  lucas 2 [2, 2, 5, 37, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr21757 : Nat.Prime 21757 := 
  lucas 5 [2, 2, 3, 7, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32730665119 : Nat.Prime 32730665119 := 
  lucas 11 [2, 3, 157, 1597, 21757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr1597, pr21757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item242957992453085821 : Extra.Classified 242957992453085821 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 1060421, 32730665119] ⟨pr7, pr1060421, pr32730665119, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr4558627 : Nat.Prime 4558627 := 
  lucas 2 [2, 3, 3, 3, 29, 41, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr29, pr41, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6577 : Nat.Prime 6577 := by norm_num
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr1048860499 : Nat.Prime 1048860499 := 
  lucas 2 [2, 3, 7, 3797, 6577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr3797, pr6577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item243849553288718539 : Extra.Classified 243849553288718539 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 4558627, 1048860499] ⟨pr3, pr17, pr4558627, pr1048860499, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr23893 : Nat.Prime 23893 := 
  lucas 5 [2, 2, 3, 11, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr25771 : Nat.Prime 25771 := 
  lucas 2 [2, 3, 5, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257711 : Nat.Prime 257711 := 
  lucas 11 [2, 5, 25771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr25771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr610837 : Nat.Prime 610837 := 
  lucas 6 [2, 2, 3, 109, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr109, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item244479433981806839 : Extra.Classified 244479433981806839 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 13, 23893, 257711, 610837] ⟨pr5, pr13, pr23893, pr257711, pr610837, trivial⟩ (by decide +kernel)⟩
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr5051 : Nat.Prime 5051 := by norm_num
theorem pr1010201 : Nat.Prime 1010201 := 
  lucas 3 [2, 2, 2, 5, 5, 5051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr350344433 : Nat.Prime 350344433 := 
  lucas 3 [2, 2, 2, 2, 17, 479, 2689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr479, pr2689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item244557542923690187 : Extra.Classified 244557542923690187 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [691, 1010201, 350344433] ⟨pr691, pr1010201, pr350344433, trivial⟩ (by decide +kernel)⟩
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr70241 : Nat.Prime 70241 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr215133671 : Nat.Prime 215133671 := 
  lucas 7 [2, 5, 3271, 6577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3271, pr6577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item244756174179765091 : Extra.Classified 244756174179765091 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 5399, 70241, 215133671] ⟨pr3, pr5399, pr70241, pr215133671, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [231348667827303499, 231820398986663407, 232591612164259189, 233183132249683457, 233436189644464171, 233863219047171037, 234591184770357703, 235422219574053877, 236598493216376531, 236743093505960203, 237205819538002739, 237839317564003787, 238223545019312323, 238930192542653383, 239343056713448381, 239425400624229121, 239505261424728349, 240516216113176327, 241069304360961785, 242957992453085821, 243849553288718539, 244479433981806839, 244557542923690187, 244756174179765091]
theorem checked : Safe Extra.Classified entries :=
  cons item231348667827303499 (
  cons item231820398986663407 (
  cons item232591612164259189 (
  cons item233183132249683457 (
  cons item233436189644464171 (
  cons item233863219047171037 (
  cons item234591184770357703 (
  cons item235422219574053877 (
  cons item236598493216376531 (
  cons item236743093505960203 (
  cons item237205819538002739 (
  cons item237839317564003787 (
  cons item238223545019312323 (
  cons item238930192542653383 (
  cons item239343056713448381 (
  cons item239425400624229121 (
  cons item239505261424728349 (
  cons item240516216113176327 (
  cons item241069304360961785 (
  cons item242957992453085821 (
  cons item243849553288718539 (
  cons item244479433981806839 (
  cons item244557542923690187 (
  cons item244756174179765091 (nil))))))))))))))))))))))))
end Sieve.Check15b1
