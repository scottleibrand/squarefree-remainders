import Extra
namespace Sieve.Check15b109
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5261 : Nat.Prime 5261 := by norm_num
theorem pr168353 : Nat.Prime 168353 := 
  lucas 3 [2, 2, 2, 2, 2, 5261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr43579 : Nat.Prime 43579 := 
  lucas 2 [2, 3, 3, 3, 3, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49680061 : Nat.Prime 49680061 := 
  lucas 2 [2, 2, 3, 5, 19, 43579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr43579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr496800611 : Nat.Prime 496800611 := 
  lucas 2 [2, 5, 49680061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr49680061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1805992597382707021 : Extra.Classified 1805992597382707021 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 13, 151, 168353, 496800611] ⟨pr11, pr13, pr151, pr168353, pr496800611, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr3433 : Nat.Prime 3433 := by norm_num
theorem pr42751 : Nat.Prime 42751 := 
  lucas 6 [2, 3, 3, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1806022080143019139 : Extra.Classified 1806022080143019139 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 43, 73, 281, 1993, 3433, 42751] ⟨pr7, pr43, pr73, pr281, pr1993, pr3433, pr42751, trivial⟩ (by decide +kernel)⟩
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr3191 : Nat.Prime 3191 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr13147 : Nat.Prime 13147 := 
  lucas 2 [2, 3, 7, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr33223 : Nat.Prime 33223 := 
  lucas 10 [2, 3, 7, 7, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr132893 : Nat.Prime 132893 := 
  lucas 2 [2, 2, 33223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr33223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87357213551 : Nat.Prime 87357213551 := 
  lucas 11 [2, 5, 5, 13147, 132893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13147, pr132893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1807180778104569499 : Extra.Classified 1807180778104569499 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 2161, 3191, 87357213551] ⟨pr3, pr2161, pr3191, pr87357213551, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr17713 : Nat.Prime 17713 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr29179 : Nat.Prime 29179 := 
  lucas 13 [2, 3, 3, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr291791 : Nat.Prime 291791 := 
  lucas 11 [2, 5, 29179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6863 : Nat.Prime 6863 := by norm_num
theorem pr228292026163 : Nat.Prime 228292026163 := 
  lucas 2 [2, 3, 19, 6863, 291791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr6863, pr291791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1807550286763073917 : Extra.Classified 1807550286763073917 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 149, 17713, 228292026163] ⟨pr3, pr149, pr17713, pr228292026163, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr127997 : Nat.Prime 127997 := 
  lucas 2 [2, 2, 11, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr238261 : Nat.Prime 238261 := 
  lucas 2 [2, 2, 3, 5, 11, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1429567 : Nat.Prime 1429567 := 
  lucas 3 [2, 3, 238261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr238261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr365960574599 : Nat.Prime 365960574599 := 
  lucas 7 [2, 127997, 1429567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127997, pr1429567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr92953985948147 : Nat.Prime 92953985948147 := 
  lucas 2 [2, 127, 365960574599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr365960574599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1807769118719562857 : Nat.Prime 1807769118719562857 := 
  lucas 3 [2, 2, 2, 11, 13, 17, 92953985948147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr17, pr92953985948147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1807769118719562889 : Extra.Classified 1807769118719562889 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1807769118719562857] ⟨pr1807769118719562857, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr18793 : Nat.Prime 18793 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr126713 : Nat.Prime 126713 := 
  lucas 3 [2, 2, 2, 47, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149151434595307 : Nat.Prime 149151434595307 := 
  lucas 7 [2, 3, 11, 13, 73, 18793, 126713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr73, pr18793, pr126713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14020234851958859 : Nat.Prime 14020234851958859 := 
  lucas 2 [2, 47, 149151434595307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr149151434595307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1808610295902694859 : Extra.Classified 1808610295902694859 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 43, 14020234851958859] ⟨pr3, pr43, pr14020234851958859, trivial⟩ (by decide +kernel)⟩
theorem pr5081 : Nat.Prime 5081 := by norm_num
theorem pr10163 : Nat.Prime 10163 := 
  lucas 2 [2, 5081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9473 : Nat.Prime 9473 := by norm_num
theorem pr18947 : Nat.Prime 18947 := 
  lucas 2 [2, 9473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr46307 : Nat.Prime 46307 := 
  lucas 2 [2, 13, 13, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr6390367 : Nat.Prime 6390367 := 
  lucas 3 [2, 3, 23, 46307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr46307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35597015363407 : Nat.Prime 35597015363407 := 
  lucas 6 [2, 3, 7, 7, 18947, 6390367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr18947, pr6390367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1808862335691526721 : Extra.Classified 1808862335691526721 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 10163, 35597015363407] ⟨pr5, pr10163, pr35597015363407, trivial⟩ (by decide +kernel)⟩
theorem pr3571 : Nat.Prime 3571 := by norm_num
theorem pr9827393 : Nat.Prime 9827393 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 43, 3571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr43, pr3571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr7349497 : Nat.Prime 7349497 := 
  lucas 5 [2, 2, 2, 3, 7, 11, 41, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr41, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr361854240810318211 : Nat.Prime 361854240810318211 := 
  lucas 13 [2, 3, 5, 167, 7349497, 9827393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr167, pr7349497, pr9827393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1809271204051591057 : Extra.Classified 1809271204051591057 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 361854240810318211] ⟨pr5, pr361854240810318211, trivial⟩ (by decide +kernel)⟩
theorem pr32401 : Nat.Prime 32401 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 3, 5, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr156496831 : Nat.Prime 156496831 := 
  lucas 24 [2, 3, 5, 7, 23, 32401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr23, pr32401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr3857248627 : Nat.Prime 3857248627 := 
  lucas 2 [2, 3, 7, 11, 17, 23, 131, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr17, pr23, pr131, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1810941559513803623 : Extra.Classified 1810941559513803623 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 156496831, 3857248627] ⟨pr3, pr156496831, pr3857248627, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr252391 : Nat.Prime 252391 := 
  lucas 3 [2, 3, 5, 47, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr419383 : Nat.Prime 419383 := 
  lucas 3 [2, 3, 3, 23, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2516299 : Nat.Prime 2516299 := 
  lucas 3 [2, 3, 419383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr419383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5821 : Nat.Prime 5821 := by norm_num
theorem pr258780619783790231 : Nat.Prime 258780619783790231 := 
  lucas 7 [2, 5, 7, 5821, 252391, 2516299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr5821, pr252391, pr2516299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1811464338486531649 : Extra.Classified 1811464338486531649 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 258780619783790231] ⟨pr7, pr258780619783790231, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr93045283 : Nat.Prime 93045283 := 
  lucas 2 [2, 3, 11, 29, 173, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr173, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr19841 : Nat.Prime 19841 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1622596981 : Nat.Prime 1622596981 := 
  lucas 7 [2, 2, 3, 5, 29, 47, 19841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr29, pr47, pr19841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19471163773 : Nat.Prime 19471163773 := 
  lucas 2 [2, 2, 3, 1622596981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1622596981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1811699943598132823 : Extra.Classified 1811699943598132823 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [93045283, 19471163773] ⟨pr93045283, pr19471163773, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr101119 : Nat.Prime 101119 := 
  lucas 3 [2, 3, 19, 887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1011191 : Nat.Prime 1011191 := 
  lucas 17 [2, 5, 101119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr101119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr6697109 : Nat.Prime 6697109 := 
  lucas 2 [2, 2, 11, 11, 101, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr101, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13394219 : Nat.Prime 13394219 := 
  lucas 2 [2, 6697109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6697109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1812080516682778787 : Extra.Classified 1812080516682778787 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 23, 277, 1011191, 13394219] ⟨pr3, pr7, pr23, pr277, pr1011191, pr13394219, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr42293 : Nat.Prime 42293 := 
  lucas 2 [2, 2, 97, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr6368053 : Nat.Prime 6368053 := 
  lucas 6 [2, 2, 3, 29, 29, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr29, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22924990801 : Nat.Prime 22924990801 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 5, 5, 6368053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr6368053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1812120042584369729 : Extra.Classified 1812120042584369729 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 89, 42293, 22924990801] ⟨pr3, pr7, pr89, pr42293, pr22924990801, trivial⟩ (by decide +kernel)⟩
theorem pr6673 : Nat.Prime 6673 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr11497 : Nat.Prime 11497 := 
  lucas 7 [2, 2, 2, 3, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2414371 : Nat.Prime 2414371 := 
  lucas 2 [2, 3, 5, 7, 11497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr3309461 : Nat.Prime 3309461 := 
  lucas 14 [2, 2, 5, 7, 7, 11, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr11, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6618923 : Nat.Prime 6618923 := 
  lucas 2 [2, 3309461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3309461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1812847955157358337 : Extra.Classified 1812847955157358337 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [17, 6673, 2414371, 6618923] ⟨pr17, pr6673, pr2414371, pr6618923, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr1091 : Nat.Prime 1091 := by norm_num
theorem pr1664867 : Nat.Prime 1664867 := 
  lucas 2 [2, 7, 109, 1091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr109, pr1091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239740849 : Nat.Prime 239740849 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 1664867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr1664867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2188482011803669 : Nat.Prime 2188482011803669 := 
  lucas 2 [2, 2, 3, 7, 109, 997, 239740849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr109, pr997, pr239740849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21884820118036691 : Nat.Prime 21884820118036691 := 
  lucas 2 [2, 5, 2188482011803669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2188482011803669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1816440069797049449 : Extra.Classified 1816440069797049449 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [83, 21884820118036691] ⟨pr83, pr21884820118036691, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr265163 : Nat.Prime 265163 := 
  lucas 2 [2, 197, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3459316499 : Nat.Prime 3459316499 := 
  lucas 2 [2, 11, 593, 265163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr593, pr265163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr2414602916303 : Nat.Prime 2414602916303 := 
  lucas 5 [2, 349, 3459316499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr349, pr3459316499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439457730767147 : Nat.Prime 439457730767147 := 
  lucas 2 [2, 7, 13, 2414602916303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr2414602916303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1817157716722152877 : Extra.Classified 1817157716722152877 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 827, 439457730767147] ⟨pr5, pr827, pr439457730767147, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr18353 : Nat.Prime 18353 := 
  lucas 3 [2, 2, 2, 2, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110119 : Nat.Prime 110119 := 
  lucas 3 [2, 3, 18353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr18353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr213751 : Nat.Prime 213751 := 
  lucas 3 [2, 3, 3, 5, 5, 5, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr459607 : Nat.Prime 459607 := 
  lucas 6 [2, 3, 7, 31, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1838429 : Nat.Prime 1838429 := 
  lucas 2 [2, 2, 459607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr459607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3676859 : Nat.Prime 3676859 := 
  lucas 2 [2, 1838429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1838429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1817467630319776439 : Extra.Classified 1817467630319776439 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 110119, 213751, 3676859] ⟨pr3, pr7, pr110119, pr213751, pr3676859, trivial⟩ (by decide +kernel)⟩
theorem pr63493 : Nat.Prime 63493 := 
  lucas 2 [2, 2, 3, 11, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6263 : Nat.Prime 6263 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr24509 : Nat.Prime 24509 := 
  lucas 2 [2, 2, 11, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49019 : Nat.Prime 49019 := 
  lucas 2 [2, 24509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr24509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86547729047793241 : Nat.Prime 86547729047793241 := 
  lucas 11 [2, 2, 2, 3, 5, 37, 6263, 49019, 63493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr37, pr6263, pr49019, pr63493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1817502310003662157 : Extra.Classified 1817502310003662157 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 86547729047793241] ⟨pr3, pr7, pr86547729047793241, trivial⟩ (by decide +kernel)⟩
theorem pr2777 : Nat.Prime 2777 := by norm_num
theorem pr15973 : Nat.Prime 15973 := 
  lucas 7 [2, 2, 3, 11, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6900337 : Nat.Prime 6900337 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 3, 15973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr15973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276013481 : Nat.Prime 276013481 := 
  lucas 3 [2, 2, 2, 5, 6900337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr6900337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr6235144535791 : Nat.Prime 6235144535791 := 
  lucas 21 [2, 3, 3, 5, 251, 276013481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr251, pr276013481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1818074619468618799 : Extra.Classified 1818074619468618799 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 2777, 6235144535791] ⟨pr3, pr5, pr7, pr2777, pr6235144535791, trivial⟩ (by decide +kernel)⟩
theorem pr4231 : Nat.Prime 4231 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr5437 : Nat.Prime 5437 := by norm_num
theorem pr5800191601 : Nat.Prime 5800191601 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 5, 7, 127, 5437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr7, pr127, pr5437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17910991663889 : Nat.Prime 17910991663889 := 
  lucas 3 [2, 2, 2, 2, 193, 5800191601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr193, pr5800191601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143287933311113 : Nat.Prime 143287933311113 := 
  lucas 3 [2, 2, 2, 17910991663889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17910991663889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1818753737517957341 : Extra.Classified 1818753737517957341 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 4231, 143287933311113] ⟨pr3, pr4231, pr143287933311113, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr11351 : Nat.Prime 11351 := 
  lucas 7 [2, 5, 5, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr681061 : Nat.Prime 681061 := 
  lucas 6 [2, 2, 3, 5, 11351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59929 : Nat.Prime 59929 := 
  lucas 19 [2, 2, 2, 3, 11, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11386511 : Nat.Prime 11386511 := 
  lucas 11 [2, 5, 19, 59929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr59929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7879465613 : Nat.Prime 7879465613 := 
  lucas 2 [2, 2, 173, 11386511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr173, pr11386511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1819208491420978739 : Extra.Classified 1819208491420978739 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 113, 681061, 7879465613] ⟨pr3, pr113, pr681061, pr7879465613, trivial⟩ (by decide +kernel)⟩
theorem pr4001 : Nat.Prime 4001 := by norm_num
theorem pr5477 : Nat.Prime 5477 := by norm_num
theorem pr5749 : Nat.Prime 5749 := by norm_num
theorem pr8293 : Nat.Prime 8293 := by norm_num
theorem item1821011353236853859 : Extra.Classified 1821011353236853859 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 83, 4001, 5477, 5749, 8293] ⟨pr3, pr7, pr83, pr4001, pr5477, pr5749, pr8293, trivial⟩ (by decide +kernel)⟩
theorem pr16183 : Nat.Prime 16183 := 
  lucas 3 [2, 3, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2136157 : Nat.Prime 2136157 := 
  lucas 2 [2, 2, 3, 11, 16183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr16183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr18138509957 : Nat.Prime 18138509957 := 
  lucas 2 [2, 2, 7, 97, 619, 10789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr97, pr619, pr10789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1821095135668120799 : Extra.Classified 1821095135668120799 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [47, 2136157, 18138509957] ⟨pr47, pr2136157, pr18138509957, trivial⟩ (by decide +kernel)⟩
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr192553 : Nat.Prime 192553 := 
  lucas 5 [2, 2, 2, 3, 71, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr71, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3671 : Nat.Prime 3671 := by norm_num
theorem pr3068957 : Nat.Prime 3068957 := 
  lucas 3 [2, 2, 11, 19, 3671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19, pr3671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1821838891555395731 : Extra.Classified 1821838891555395731 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [17, 151, 1201, 192553, 3068957] ⟨pr17, pr151, pr1201, pr192553, pr3068957, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1805992597382707021, 1806022080143019139, 1807180778104569499, 1807550286763073917, 1807769118719562889, 1808610295902694859, 1808862335691526721, 1809271204051591057, 1810941559513803623, 1811464338486531649, 1811699943598132823, 1812080516682778787, 1812120042584369729, 1812847955157358337, 1816440069797049449, 1817157716722152877, 1817467630319776439, 1817502310003662157, 1818074619468618799, 1818753737517957341, 1819208491420978739, 1821011353236853859, 1821095135668120799, 1821838891555395731]
theorem checked : Safe Extra.Classified entries :=
  cons item1805992597382707021 (
  cons item1806022080143019139 (
  cons item1807180778104569499 (
  cons item1807550286763073917 (
  cons item1807769118719562889 (
  cons item1808610295902694859 (
  cons item1808862335691526721 (
  cons item1809271204051591057 (
  cons item1810941559513803623 (
  cons item1811464338486531649 (
  cons item1811699943598132823 (
  cons item1812080516682778787 (
  cons item1812120042584369729 (
  cons item1812847955157358337 (
  cons item1816440069797049449 (
  cons item1817157716722152877 (
  cons item1817467630319776439 (
  cons item1817502310003662157 (
  cons item1818074619468618799 (
  cons item1818753737517957341 (
  cons item1819208491420978739 (
  cons item1821011353236853859 (
  cons item1821095135668120799 (
  cons item1821838891555395731 (nil))))))))))))))))))))))))
end Sieve.Check15b109
