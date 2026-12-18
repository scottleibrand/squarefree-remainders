import Extra
namespace Sieve.Check15b112
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr82847 : Nat.Prime 82847 := 
  lucas 5 [2, 23, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr8237 : Nat.Prime 8237 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr37708987 : Nat.Prime 37708987 := 
  lucas 2 [2, 3, 7, 109, 8237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr109, pr8237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1174634945051 : Nat.Prime 1174634945051 := 
  lucas 6 [2, 5, 5, 7, 89, 37708987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr89, pr37708987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1848984644560167839 : Extra.Classified 1848984644560167839 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [19, 82847, 1174634945051] ⟨pr19, pr82847, pr1174634945051, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr26759 : Nat.Prime 26759 := 
  lucas 13 [2, 17, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr412302673 : Nat.Prime 412302673 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 107, 26759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr107, pr26759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr21311925167371 : Nat.Prime 21311925167371 := 
  lucas 3 [2, 3, 5, 1723, 412302673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1723, pr412302673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1849129187146944817 : Extra.Classified 1849129187146944817 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 37, 67, 21311925167371] ⟨pr5, pr7, pr37, pr67, pr21311925167371, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr6311 : Nat.Prime 6311 := by norm_num
theorem pr315551 : Nat.Prime 315551 := 
  lucas 11 [2, 5, 5, 6311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr6311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20826367 : Nat.Prime 20826367 := 
  lucas 3 [2, 3, 11, 315551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr315551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr69560065781 : Nat.Prime 69560065781 := 
  lucas 2 [2, 2, 5, 167, 20826367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr167, pr20826367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617076108111539407 : Nat.Prime 617076108111539407 := 
  lucas 3 [2, 3, 11, 257, 523, 69560065781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr257, pr523, pr69560065781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1851228324334622317 : Extra.Classified 1851228324334622317 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 617076108111539407] ⟨pr3, pr617076108111539407, trivial⟩ (by decide +kernel)⟩
theorem pr4933 : Nat.Prime 4933 := by norm_num
theorem pr78929 : Nat.Prime 78929 := 
  lucas 3 [2, 2, 2, 2, 4933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr4933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29045873 : Nat.Prime 29045873 := 
  lucas 3 [2, 2, 2, 2, 23, 78929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr78929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr20353 : Nat.Prime 20353 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2417 : Nat.Prime 2417 := by norm_num
theorem pr14503 : Nat.Prime 14503 := 
  lucas 3 [2, 3, 2417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58013 : Nat.Prime 58013 := 
  lucas 2 [2, 2, 14503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr14503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21253294603 : Nat.Prime 21253294603 := 
  lucas 5 [2, 3, 3, 20353, 58013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr20353, pr58013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1851961487610970289 : Extra.Classified 1851961487610970289 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 29045873, 21253294603] ⟨pr3, pr29045873, pr21253294603, trivial⟩ (by decide +kernel)⟩
theorem pr6719 : Nat.Prime 6719 := by norm_num
theorem pr6007 : Nat.Prime 6007 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr102161 : Nat.Prime 102161 := 
  lucas 6 [2, 2, 2, 2, 5, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr91886475145711 : Nat.Prime 91886475145711 := 
  lucas 6 [2, 3, 5, 7, 23, 31, 6007, 102161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr23, pr31, pr6007, pr102161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1852155679512096659 : Extra.Classified 1852155679512096659 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 6719, 91886475145711] ⟨pr3, pr6719, pr91886475145711, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1113451 : Nat.Prime 1113451 := 
  lucas 2 [2, 3, 5, 5, 13, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr809749 : Nat.Prime 809749 := 
  lucas 2 [2, 2, 3, 3, 83, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr83, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237726111421 : Nat.Prime 237726111421 := 
  lucas 2 [2, 2, 3, 3, 5, 7, 233, 809749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr233, pr809749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1852874635414768121 : Extra.Classified 1852874635414768121 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 1113451, 237726111421] ⟨pr7, pr1113451, pr237726111421, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr14437 : Nat.Prime 14437 := 
  lucas 5 [2, 2, 3, 3, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37907 : Nat.Prime 37907 := 
  lucas 2 [2, 11, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4733 : Nat.Prime 4733 := by norm_num
theorem pr10360789912589 : Nat.Prime 10360789912589 := 
  lucas 2 [2, 2, 4733, 14437, 37907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4733, pr14437, pr37907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82886319300713 : Nat.Prime 82886319300713 := 
  lucas 3 [2, 2, 2, 10360789912589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr10360789912589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1852923667967440139 : Extra.Classified 1852923667967440139 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 17, 263, 82886319300713] ⟨pr5, pr17, pr263, pr82886319300713, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr13907 : Nat.Prime 13907 := 
  lucas 2 [2, 17, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr92064341 : Nat.Prime 92064341 := 
  lucas 2 [2, 2, 5, 331, 13907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr331, pr13907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9829 : Nat.Prime 9829 := by norm_num
theorem pr39317 : Nat.Prime 39317 := 
  lucas 2 [2, 2, 9829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr18170862349386941 : Nat.Prime 18170862349386941 := 
  lucas 2 [2, 2, 5, 251, 39317, 92064341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr251, pr39317, pr92064341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36341724698773883 : Nat.Prime 36341724698773883 := 
  lucas 2 [2, 18170862349386941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr18170862349386941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1853427959637468041 : Extra.Classified 1853427959637468041 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 36341724698773883] ⟨pr3, pr17, pr36341724698773883, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr41641 : Nat.Prime 41641 := 
  lucas 13 [2, 2, 2, 3, 5, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr85369 : Nat.Prime 85369 := 
  lucas 17 [2, 2, 2, 3, 3557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr2190737 : Nat.Prime 2190737 := 
  lucas 3 [2, 2, 2, 2, 269, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr269, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30670319 : Nat.Prime 30670319 := 
  lucas 7 [2, 7, 2190737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2190737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1853482795269729023 : Extra.Classified 1853482795269729023 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [17, 41641, 85369, 30670319] ⟨pr17, pr41641, pr85369, pr30670319, trivial⟩ (by decide +kernel)⟩
theorem pr4817 : Nat.Prime 4817 := by norm_num
theorem pr6589657 : Nat.Prime 6589657 := 
  lucas 5 [2, 2, 2, 3, 3, 19, 4817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr19, pr4817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr26119 : Nat.Prime 26119 := 
  lucas 3 [2, 3, 3, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1803621427 : Nat.Prime 1803621427 := 
  lucas 2 [2, 3, 17, 677, 26119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr677, pr26119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr618032821212588029 : Nat.Prime 618032821212588029 := 
  lucas 2 [2, 2, 13, 6589657, 1803621427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr6589657, pr1803621427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1854098463637764103 : Extra.Classified 1854098463637764103 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 618032821212588029] ⟨pr3, pr618032821212588029, trivial⟩ (by decide +kernel)⟩
theorem pr5807 : Nat.Prime 5807 := by norm_num
theorem pr7621 : Nat.Prime 7621 := by norm_num
theorem pr1356539 : Nat.Prime 1356539 := 
  lucas 2 [2, 89, 7621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr7621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2713079 : Nat.Prime 2713079 := 
  lucas 13 [2, 1356539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1356539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1401067 : Nat.Prime 1401067 := 
  lucas 2 [2, 3, 3, 277, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr277, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39229877 : Nat.Prime 39229877 := 
  lucas 2 [2, 2, 7, 1401067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1401067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1854182453891013191 : Extra.Classified 1854182453891013191 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5807, 2713079, 39229877] ⟨pr3, pr5807, pr2713079, pr39229877, trivial⟩ (by decide +kernel)⟩
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr234869 : Nat.Prime 234869 := 
  lucas 2 [2, 2, 71, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr36037 : Nat.Prime 36037 := 
  lucas 2 [2, 2, 3, 3, 7, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12757099 : Nat.Prime 12757099 := 
  lucas 3 [2, 3, 59, 36037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr36037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1854446234608641629 : Extra.Classified 1854446234608641629 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [397, 1559, 234869, 12757099] ⟨pr397, pr1559, pr234869, pr12757099, trivial⟩ (by decide +kernel)⟩
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr38652997 : Nat.Prime 38652997 := 
  lucas 2 [2, 2, 3, 41, 251, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr251, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr29387 : Nat.Prime 29387 := 
  lucas 2 [2, 7, 2099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr265031710303286837 : Nat.Prime 265031710303286837 := 
  lucas 2 [2, 2, 7, 13, 641, 29387, 38652997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr641, pr29387, pr38652997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1855221972123007867 : Extra.Classified 1855221972123007867 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 265031710303286837] ⟨pr7, pr265031710303286837, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr18223 : Nat.Prime 18223 := 
  lucas 3 [2, 3, 3037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr568229587 : Nat.Prime 568229587 := 
  lucas 2 [2, 3, 5197, 18223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5197, pr18223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1855569320501188639 : Extra.Classified 1855569320501188639 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 577, 733, 1103, 568229587] ⟨pr7, pr577, pr733, pr1103, pr568229587, trivial⟩ (by decide +kernel)⟩
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr55621 : Nat.Prime 55621 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr29411 : Nat.Prime 29411 := 
  lucas 2 [2, 5, 17, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2646991 : Nat.Prime 2646991 := 
  lucas 6 [2, 3, 3, 5, 29411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr29411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27973374418091 : Nat.Prime 27973374418091 := 
  lucas 2 [2, 5, 19, 55621, 2646991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr55621, pr2646991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1856061366014755957 : Extra.Classified 1856061366014755957 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 17, 1301, 27973374418091] ⟨pr3, pr17, pr1301, pr27973374418091, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr271097 : Nat.Prime 271097 := 
  lucas 3 [2, 2, 2, 7, 47, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr47, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr71527 : Nat.Prime 71527 := 
  lucas 3 [2, 3, 7, 13, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr7046840041 : Nat.Prime 7046840041 := 
  lucas 11 [2, 2, 2, 3, 5, 821, 71527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr821, pr71527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6849528519853 : Nat.Prime 6849528519853 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 7046840041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr7046840041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1856886633146590789 : Extra.Classified 1856886633146590789 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [271097, 6849528519853] ⟨pr271097, pr6849528519853, trivial⟩ (by decide +kernel)⟩
theorem pr5869 : Nat.Prime 5869 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr62141 : Nat.Prime 62141 := 
  lucas 2 [2, 2, 5, 13, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr7785397327 : Nat.Prime 7785397327 := 
  lucas 3 [2, 3, 7, 19, 157, 62141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr157, pr62141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15072529225073 : Nat.Prime 15072529225073 := 
  lucas 3 [2, 2, 2, 2, 11, 11, 7785397327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr11, pr7785397327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1857674154461022209 : Extra.Classified 1857674154461022209 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 5869, 15072529225073] ⟨pr3, pr7, pr5869, pr15072529225073, trivial⟩ (by decide +kernel)⟩
theorem pr2441 : Nat.Prime 2441 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr3080543 : Nat.Prime 3080543 := 
  lucas 5 [2, 631, 2441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr631, pr2441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr4973 : Nat.Prime 4973 := by norm_num
theorem pr1845241597 : Nat.Prime 1845241597 := 
  lucas 2 [2, 2, 3, 3, 11, 937, 4973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr937, pr4973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1858781169777724949 : Extra.Classified 1858781169777724949 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 109, 3080543, 1845241597] ⟨pr3, pr109, pr3080543, pr1845241597, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr90887 : Nat.Prime 90887 := 
  lucas 5 [2, 29, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2363063 : Nat.Prime 2363063 := 
  lucas 5 [2, 13, 90887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr90887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283567561 : Nat.Prime 283567561 := 
  lucas 22 [2, 2, 2, 3, 5, 2363063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2363063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr91045057 : Nat.Prime 91045057 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 173, 2741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr173, pr2741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr546270343 : Nat.Prime 546270343 := 
  lucas 3 [2, 3, 91045057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr91045057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6555244117 : Nat.Prime 6555244117 := 
  lucas 2 [2, 2, 3, 546270343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr546270343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1858854586017292733 : Extra.Classified 1858854586017292733 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [283567561, 6555244117] ⟨pr283567561, pr6555244117, trivial⟩ (by decide +kernel)⟩
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr281357 : Nat.Prime 281357 := 
  lucas 2 [2, 2, 31, 2269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr2269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1688143 : Nat.Prime 1688143 := 
  lucas 5 [2, 3, 281357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr281357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5351 : Nat.Prime 5351 := by norm_num
theorem pr20751179 : Nat.Prime 20751179 := 
  lucas 2 [2, 7, 277, 5351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr277, pr5351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41502359 : Nat.Prime 41502359 := 
  lucas 13 [2, 20751179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20751179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr157376945329 : Nat.Prime 157376945329 := 
  lucas 11 [2, 2, 2, 2, 3, 79, 41502359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr79, pr41502359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1859723520329738333 : Extra.Classified 1859723520329738333 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 1688143, 157376945329] ⟨pr7, pr1688143, pr157376945329, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr6451 : Nat.Prime 6451 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr772003 : Nat.Prime 772003 := 
  lucas 2 [2, 3, 3, 7, 11, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr142099 : Nat.Prime 142099 := 
  lucas 2 [2, 3, 11, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1705189 : Nat.Prime 1705189 := 
  lucas 6 [2, 2, 3, 142099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr142099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1859784685353727031 : Extra.Classified 1859784685353727031 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 73, 6451, 772003, 1705189] ⟨pr3, pr73, pr6451, pr772003, pr1705189, trivial⟩ (by decide +kernel)⟩
theorem pr4813 : Nat.Prime 4813 := by norm_num
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr36691 : Nat.Prime 36691 := 
  lucas 2 [2, 3, 5, 1223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587057 : Nat.Prime 587057 := 
  lucas 3 [2, 2, 2, 2, 36691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr36691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19645275449 : Nat.Prime 19645275449 := 
  lucas 3 [2, 2, 2, 47, 89, 587057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr89, pr587057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1859946372888583891 : Extra.Classified 1859946372888583891 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 79, 83, 4813, 19645275449] ⟨pr3, pr79, pr83, pr4813, pr19645275449, trivial⟩ (by decide +kernel)⟩
theorem pr131221 : Nat.Prime 131221 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr3, pr5, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr403993 : Nat.Prime 403993 := 
  lucas 5 [2, 2, 2, 3, 3, 31, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr31, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr11698649 : Nat.Prime 11698649 := 
  lucas 6 [2, 2, 2, 13, 197, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr197, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1860519168283121039 : Extra.Classified 1860519168283121039 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 131221, 403993, 11698649] ⟨pr3, pr131221, pr403993, pr11698649, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr25457 : Nat.Prime 25457 := 
  lucas 3 [2, 2, 2, 2, 37, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr37, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253398979 : Nat.Prime 253398979 := 
  lucas 2 [2, 3, 3, 7, 79, 25457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr79, pr25457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr3083 : Nat.Prime 3083 := by norm_num
theorem pr7347294613 : Nat.Prime 7347294613 := 
  lucas 2 [2, 2, 3, 3, 7, 7, 7, 193, 3083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr7, pr193, pr3083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1861796953346404223 : Extra.Classified 1861796953346404223 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [253398979, 7347294613] ⟨pr253398979, pr7347294613, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1848984644560167839, 1849129187146944817, 1851228324334622317, 1851961487610970289, 1852155679512096659, 1852874635414768121, 1852923667967440139, 1853427959637468041, 1853482795269729023, 1854098463637764103, 1854182453891013191, 1854446234608641629, 1855221972123007867, 1855569320501188639, 1856061366014755957, 1856886633146590789, 1857674154461022209, 1858781169777724949, 1858854586017292733, 1859723520329738333, 1859784685353727031, 1859946372888583891, 1860519168283121039, 1861796953346404223]
theorem checked : Safe Extra.Classified entries :=
  cons item1848984644560167839 (
  cons item1849129187146944817 (
  cons item1851228324334622317 (
  cons item1851961487610970289 (
  cons item1852155679512096659 (
  cons item1852874635414768121 (
  cons item1852923667967440139 (
  cons item1853427959637468041 (
  cons item1853482795269729023 (
  cons item1854098463637764103 (
  cons item1854182453891013191 (
  cons item1854446234608641629 (
  cons item1855221972123007867 (
  cons item1855569320501188639 (
  cons item1856061366014755957 (
  cons item1856886633146590789 (
  cons item1857674154461022209 (
  cons item1858781169777724949 (
  cons item1858854586017292733 (
  cons item1859723520329738333 (
  cons item1859784685353727031 (
  cons item1859946372888583891 (
  cons item1860519168283121039 (
  cons item1861796953346404223 (nil))))))))))))))))))))))))
end Sieve.Check15b112
