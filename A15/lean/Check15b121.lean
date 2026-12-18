import Extra
namespace Sieve.Check15b121
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3491 : Nat.Prime 3491 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr9923 : Nat.Prime 9923 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr318468763 : Nat.Prime 318468763 := 
  lucas 3 [2, 3, 3, 1783, 9923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1783, pr9923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr114128376721259 : Nat.Prime 114128376721259 := 
  lucas 2 [2, 59, 3037, 318468763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr3037, pr318468763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1992110815669584037 : Extra.Classified 1992110815669584037 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 3491, 114128376721259] ⟨pr5, pr3491, pr114128376721259, trivial⟩ (by decide +kernel)⟩
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr184816703 : Nat.Prime 184816703 := 
  lucas 5 [2, 7, 37, 61, 5849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr37, pr61, pr5849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5770716734473 : Nat.Prime 5770716734473 := 
  lucas 5 [2, 2, 2, 3, 1301, 184816703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1301, pr184816703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr519364506102571 : Nat.Prime 519364506102571 := 
  lucas 3 [2, 3, 3, 5, 5770716734473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5770716734473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1992801609915565439 : Extra.Classified 1992801609915565439 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 1279, 519364506102571] ⟨pr3, pr1279, pr519364506102571, trivial⟩ (by decide +kernel)⟩
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr75941 : Nat.Prime 75941 := 
  lucas 2 [2, 2, 5, 3797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151883 : Nat.Prime 151883 := 
  lucas 2 [2, 75941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr75941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4556491 : Nat.Prime 4556491 := 
  lucas 11 [2, 3, 5, 151883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr151883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr3026503 : Nat.Prime 3026503 := 
  lucas 7 [2, 3, 3, 277, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr277, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12106013 : Nat.Prime 12106013 := 
  lucas 2 [2, 2, 3026503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3026503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145877456651 : Nat.Prime 145877456651 := 
  lucas 14 [2, 5, 5, 241, 12106013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr241, pr12106013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1994067954999516971 : Extra.Classified 1994067954999516971 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 4556491, 145877456651] ⟨pr3, pr4556491, pr145877456651, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr44129 : Nat.Prime 44129 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr3442063 : Nat.Prime 3442063 := 
  lucas 6 [2, 3, 13, 44129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr44129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6411823408064513 : Nat.Prime 6411823408064513 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 337, 2699, 3442063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr337, pr2699, pr3442063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1994077079908067639 : Extra.Classified 1994077079908067639 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [311, 6411823408064513] ⟨pr311, pr6411823408064513, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr3052963 : Nat.Prime 3052963 := 
  lucas 2 [2, 3, 3, 11, 17, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr17, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18317779 : Nat.Prime 18317779 := 
  lucas 2 [2, 3, 3052963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3052963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr21613 : Nat.Prime 21613 := 
  lucas 2 [2, 2, 3, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120859897 : Nat.Prime 120859897 := 
  lucas 15 [2, 2, 2, 3, 233, 21613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr233, pr21613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1994710279771099559 : Extra.Classified 1994710279771099559 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [17, 53, 18317779, 120859897] ⟨pr17, pr53, pr18317779, pr120859897, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2659 : Nat.Prime 2659 := by norm_num
theorem pr4793 : Nat.Prime 4793 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr389168708633 : Nat.Prime 389168708633 := 
  lucas 3 [2, 2, 2, 11, 347, 2659, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr347, pr2659, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2335012251799 : Nat.Prime 2335012251799 := 
  lucas 3 [2, 3, 389168708633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr389168708633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181388421744249919 : Nat.Prime 181388421744249919 := 
  lucas 3 [2, 3, 11, 11, 107, 2335012251799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr107, pr2335012251799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1995272639186751157 : Extra.Classified 1995272639186751157 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 181388421744249919] ⟨pr11, pr181388421744249919, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr7243 : Nat.Prime 7243 := by norm_num
theorem pr8693 : Nat.Prime 8693 := by norm_num
theorem pr17387 : Nat.Prime 17387 := 
  lucas 2 [2, 8693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104323 : Nat.Prime 104323 := 
  lucas 5 [2, 3, 17387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr13763 : Nat.Prime 13763 := 
  lucas 2 [2, 7, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1266197 : Nat.Prime 1266197 := 
  lucas 2 [2, 2, 23, 13763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr13763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17726759 : Nat.Prime 17726759 := 
  lucas 13 [2, 7, 1266197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1266197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1995786871706989523 : Extra.Classified 1995786871706989523 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [149, 7243, 104323, 17726759] ⟨pr149, pr7243, pr104323, pr17726759, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr9677 : Nat.Prime 9677 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr10266743 : Nat.Prime 10266743 := 
  lucas 5 [2, 17, 71, 4253] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr71, pr4253, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118334479819 : Nat.Prime 118334479819 := 
  lucas 2 [2, 3, 17, 113, 10266743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, pr10266743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1995948972786351073 : Extra.Classified 1995948972786351073 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 83, 9677, 118334479819] ⟨pr3, pr7, pr83, pr9677, pr118334479819, trivial⟩ (by decide +kernel)⟩
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr7907 : Nat.Prime 7907 := by norm_num
theorem pr2087 : Nat.Prime 2087 := by norm_num
theorem pr141917 : Nat.Prime 141917 := 
  lucas 2 [2, 2, 17, 2087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr2087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr249923 : Nat.Prime 249923 := 
  lucas 2 [2, 29, 31, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1998753075212955923 : Extra.Classified 1998753075212955923 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7127, 7907, 141917, 249923] ⟨pr7127, pr7907, pr141917, pr249923, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr29231 : Nat.Prime 29231 := 
  lucas 13 [2, 5, 37, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr19793 : Nat.Prime 19793 := 
  lucas 3 [2, 2, 2, 2, 1237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr78529771 : Nat.Prime 78529771 := 
  lucas 3 [2, 3, 3, 3, 5, 11, 137, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr11, pr137, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68390949325733 : Nat.Prime 68390949325733 := 
  lucas 2 [2, 2, 11, 19793, 78529771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19793, pr78529771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1999135839740501387 : Extra.Classified 1999135839740501387 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [29231, 68390949325733] ⟨pr29231, pr68390949325733, trivial⟩ (by decide +kernel)⟩
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr1741321 : Nat.Prime 1741321 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 7, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17413211 : Nat.Prime 17413211 := 
  lucas 2 [2, 5, 1741321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1741321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr11789 : Nat.Prime 11789 := 
  lucas 2 [2, 2, 7, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3280218517 : Nat.Prime 3280218517 := 
  lucas 2 [2, 2, 3, 3, 59, 131, 11789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr59, pr131, pr11789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1999169800691983049 : Extra.Classified 1999169800691983049 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 17413211, 3280218517] ⟨pr5, pr7, pr17413211, pr3280218517, trivial⟩ (by decide +kernel)⟩
theorem pr6907 : Nat.Prime 6907 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr10223 : Nat.Prime 10223 := 
  lucas 5 [2, 19, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr13167598366261 : Nat.Prime 13167598366261 := 
  lucas 7 [2, 2, 3, 3, 3, 5, 13, 17, 43, 251, 10223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr13, pr17, pr43, pr251, pr10223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr289687164057743 : Nat.Prime 289687164057743 := 
  lucas 5 [2, 11, 13167598366261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13167598366261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2000869242146830903 : Extra.Classified 2000869242146830903 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [6907, 289687164057743] ⟨pr6907, pr289687164057743, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr70619 : Nat.Prime 70619 := 
  lucas 2 [2, 17, 31, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr31, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32480123777209 : Nat.Prime 32480123777209 := 
  lucas 17 [2, 2, 2, 3, 3, 3, 61, 67, 521, 70619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr61, pr67, pr521, pr70619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2001230346408955327 : Nat.Prime 2001230346408955327 := 
  lucas 3 [2, 3, 3, 3, 7, 163, 32480123777209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr163, pr32480123777209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2001230346408959423 : Extra.Classified 2001230346408959423 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [2001230346408955327] ⟨pr2001230346408955327, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr87124361 : Nat.Prime 87124361 := 
  lucas 6 [2, 2, 2, 5, 79, 79, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr79, pr79, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1742487221 : Nat.Prime 1742487221 := 
  lucas 2 [2, 2, 5, 87124361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr87124361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125229458430991063 : Nat.Prime 125229458430991063 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 19, 43, 181, 1742487221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr19, pr43, pr181, pr1742487221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2003671334895857009 : Nat.Prime 2003671334895857009 := 
  lucas 3 [2, 2, 2, 2, 125229458430991063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr125229458430991063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2003671334895857041 : Extra.Classified 2003671334895857041 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2003671334895857009] ⟨pr2003671334895857009, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17681 : Nat.Prime 17681 := 
  lucas 3 [2, 2, 2, 2, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25153 : Nat.Prime 25153 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100613 : Nat.Prime 100613 := 
  lucas 2 [2, 2, 25153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr25153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10657 : Nat.Prime 10657 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4220173 : Nat.Prime 4220173 := 
  lucas 2 [2, 2, 3, 3, 11, 10657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr10657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2004483283479302539 : Extra.Classified 2004483283479302539 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 89, 17681, 100613, 4220173] ⟨pr3, pr89, pr17681, pr100613, pr4220173, trivial⟩ (by decide +kernel)⟩
theorem pr6359 : Nat.Prime 6359 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr247739 : Nat.Prime 247739 := 
  lucas 2 [2, 97, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr16787 : Nat.Prime 16787 := 
  lucas 2 [2, 7, 11, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1272622471 : Nat.Prime 1272622471 := 
  lucas 6 [2, 3, 5, 7, 19, 19, 16787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr19, pr19, pr16787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2004854190443575787 : Extra.Classified 2004854190443575787 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [6359, 247739, 1272622471] ⟨pr6359, pr247739, pr1272622471, trivial⟩ (by decide +kernel)⟩
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr19843 : Nat.Prime 19843 := 
  lucas 19 [2, 3, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr125201 : Nat.Prime 125201 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr250403 : Nat.Prime 250403 := 
  lucas 2 [2, 125201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr125201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr500807 : Nat.Prime 500807 := 
  lucas 5 [2, 250403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr250403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4141673891 : Nat.Prime 4141673891 := 
  lucas 6 [2, 5, 827, 500807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr827, pr500807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5917192921376137 : Nat.Prime 5917192921376137 := 
  lucas 5 [2, 2, 2, 3, 3, 19843, 4141673891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr19843, pr4141673891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2005928400346511467 : Extra.Classified 2005928400346511467 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 113, 5917192921376137] ⟨pr3, pr113, pr5917192921376137, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr22748359 : Nat.Prime 22748359 := 
  lucas 15 [2, 3, 19, 31, 41, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr31, pr41, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227483591 : Nat.Prime 227483591 := 
  lucas 17 [2, 5, 22748359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr22748359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr338683 : Nat.Prime 338683 := 
  lucas 2 [2, 3, 47, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr284493721 : Nat.Prime 284493721 := 
  lucas 11 [2, 2, 2, 3, 5, 7, 338683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr338683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2006247251370997489 : Extra.Classified 2006247251370997489 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 227483591, 284493721] ⟨pr31, pr227483591, pr284493721, trivial⟩ (by decide +kernel)⟩
theorem pr28759 : Nat.Prime 28759 := 
  lucas 3 [2, 3, 4793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr39499 : Nat.Prime 39499 := 
  lucas 2 [2, 3, 29, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7951 : Nat.Prime 7951 := by norm_num
theorem pr1256226197 : Nat.Prime 1256226197 := 
  lucas 2 [2, 2, 7951, 39499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7951, pr39499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr394455025859 : Nat.Prime 394455025859 := 
  lucas 2 [2, 157, 1256226197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157, pr1256226197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2007911379696180149 : Extra.Classified 2007911379696180149 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 59, 28759, 394455025859] ⟨pr3, pr59, pr28759, pr394455025859, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr5801 : Nat.Prime 5801 := by norm_num
theorem pr41161 : Nat.Prime 41161 := 
  lucas 22 [2, 2, 2, 3, 5, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr477549923 : Nat.Prime 477549923 := 
  lucas 2 [2, 5801, 41161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5801, pr41161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2008624141335222623 : Extra.Classified 2008624141335222623 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 103, 1459, 2153, 477549923] ⟨pr13, pr103, pr1459, pr2153, pr477549923, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr49531 : Nat.Prime 49531 := 
  lucas 10 [2, 3, 5, 13, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3764357 : Nat.Prime 3764357 := 
  lucas 2 [2, 2, 19, 49531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr49531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr255976277 : Nat.Prime 255976277 := 
  lucas 2 [2, 2, 17, 3764357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr3764357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr116437 : Nat.Prime 116437 := 
  lucas 2 [2, 2, 3, 31, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3934274488986469 : Nat.Prime 3934274488986469 := 
  lucas 2 [2, 2, 3, 11, 116437, 255976277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr116437, pr255976277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2010414263872085723 : Extra.Classified 2010414263872085723 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 73, 3934274488986469] ⟨pr7, pr73, pr3934274488986469, trivial⟩ (by decide +kernel)⟩
theorem pr8469889 : Nat.Prime 8469889 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 3, 7, 23, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr23, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90247 : Nat.Prime 90247 := 
  lucas 5 [2, 3, 13, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr360989 : Nat.Prime 360989 := 
  lucas 2 [2, 2, 90247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr90247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4164365067421003 : Nat.Prime 4164365067421003 := 
  lucas 5 [2, 3, 227, 360989, 8469889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr227, pr360989, pr8469889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2011388327564344481 : Extra.Classified 2011388327564344481 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 23, 4164365067421003] ⟨pr3, pr7, pr23, pr4164365067421003, trivial⟩ (by decide +kernel)⟩
theorem pr51429121 : Nat.Prime 51429121 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 59, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr59, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr105451837 : Nat.Prime 105451837 := 
  lucas 2 [2, 2, 3, 7, 41, 67, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr41, pr67, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2012042550640497799 : Extra.Classified 2012042550640497799 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 53, 51429121, 105451837] ⟨pr7, pr53, pr51429121, pr105451837, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr1999 : Nat.Prime 1999 := by norm_num
theorem pr4061969 : Nat.Prime 4061969 := 
  lucas 3 [2, 2, 2, 2, 127, 1999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr127, pr1999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292461769 : Nat.Prime 292461769 := 
  lucas 7 [2, 2, 2, 3, 3, 4061969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr4061969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6263 : Nat.Prime 6263 := by norm_num
theorem pr12527 : Nat.Prime 12527 := 
  lucas 5 [2, 6263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21982011481579 : Nat.Prime 21982011481579 := 
  lucas 2 [2, 3, 12527, 292461769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12527, pr292461769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2012936755391152189 : Nat.Prime 2012936755391152189 := 
  lucas 10 [2, 2, 3, 13, 587, 21982011481579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr587, pr21982011481579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2012936755391168573 : Extra.Classified 2012936755391168573 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [2012936755391152189] ⟨pr2012936755391152189, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1992110815669584037, 1992801609915565439, 1994067954999516971, 1994077079908067639, 1994710279771099559, 1995272639186751157, 1995786871706989523, 1995948972786351073, 1998753075212955923, 1999135839740501387, 1999169800691983049, 2000869242146830903, 2001230346408959423, 2003671334895857041, 2004483283479302539, 2004854190443575787, 2005928400346511467, 2006247251370997489, 2007911379696180149, 2008624141335222623, 2010414263872085723, 2011388327564344481, 2012042550640497799, 2012936755391168573]
theorem checked : Safe Extra.Classified entries :=
  cons item1992110815669584037 (
  cons item1992801609915565439 (
  cons item1994067954999516971 (
  cons item1994077079908067639 (
  cons item1994710279771099559 (
  cons item1995272639186751157 (
  cons item1995786871706989523 (
  cons item1995948972786351073 (
  cons item1998753075212955923 (
  cons item1999135839740501387 (
  cons item1999169800691983049 (
  cons item2000869242146830903 (
  cons item2001230346408959423 (
  cons item2003671334895857041 (
  cons item2004483283479302539 (
  cons item2004854190443575787 (
  cons item2005928400346511467 (
  cons item2006247251370997489 (
  cons item2007911379696180149 (
  cons item2008624141335222623 (
  cons item2010414263872085723 (
  cons item2011388327564344481 (
  cons item2012042550640497799 (
  cons item2012936755391168573 (nil))))))))))))))))))))))))
end Sieve.Check15b121
