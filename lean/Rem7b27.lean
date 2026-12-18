import Basic
namespace Sieve.Rem7b27
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item86222662653818023 : PrimeCert.Good 11 86222662653818023 :=
  composite 101 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr26183 : Nat.Prime 26183 := 
  lucas 5 [2, 13, 19, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr19, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr43853 : Nat.Prime 43853 := 
  lucas 2 [2, 2, 19, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr12980489 : Nat.Prime 12980489 := 
  lucas 3 [2, 2, 2, 37, 43853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr43853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86239842069108823 : PrimeCert.Good 11 86239842069108823 :=
  fun _ => ⟨3, by decide, by decide, success [5, 19, 2671, 26183, 12980489] ⟨pr5, pr19, pr2671, pr26183, pr12980489, trivial⟩ (by decide +kernel)⟩
theorem item86240843537933239 : PrimeCert.Good 11 86240843537933239 :=
  composite 19 (by decide +kernel)
theorem item86242859327341879 : PrimeCert.Good 11 86242859327341879 :=
  composite 53 (by decide +kernel)
theorem item86274598797542131 : PrimeCert.Good 11 86274598797542131 :=
  composite 67 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr5653 : Nat.Prime 5653 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr4663 : Nat.Prime 4663 := by norm_num
theorem pr1650703 : Nat.Prime 1650703 := 
  lucas 3 [2, 3, 59, 4663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr4663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr452292623 : Nat.Prime 452292623 := 
  lucas 5 [2, 137, 1650703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr137, pr1650703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86323025898765079 : PrimeCert.Good 11 86323025898765079 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 17, 331, 5653, 452292623] ⟨pr2, pr3, pr17, pr331, pr5653, pr452292623, trivial⟩ (by decide +kernel)⟩
theorem item86324446406908123 : PrimeCert.Good 11 86324446406908123 :=
  composite 562477 (by decide +kernel)
theorem item86428116204266923 : PrimeCert.Good 11 86428116204266923 :=
  composite 83499967 (by decide +kernel)
theorem item86441946666149887 : PrimeCert.Good 11 86441946666149887 :=
  composite 70199 (by decide +kernel)
theorem item86461769546532151 : PrimeCert.Good 11 86461769546532151 :=
  composite 479 (by decide +kernel)
theorem item86523734613389227 : PrimeCert.Good 11 86523734613389227 :=
  composite 7 (by decide +kernel)
theorem item86557628662418239 : PrimeCert.Good 11 86557628662418239 :=
  composite 17 (by decide +kernel)
theorem item86590299957013087 : PrimeCert.Good 11 86590299957013087 :=
  composite 719 (by decide +kernel)
theorem item86653587411354751 : PrimeCert.Good 11 86653587411354751 :=
  composite 751 (by decide +kernel)
theorem item86666338615267303 : PrimeCert.Good 11 86666338615267303 :=
  composite 13807 (by decide +kernel)
theorem item86674769817234523 : PrimeCert.Good 11 86674769817234523 :=
  composite 13831 (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr12941 : Nat.Prime 12941 := 
  lucas 2 [2, 2, 5, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr11057 : Nat.Prime 11057 := 
  lucas 3 [2, 2, 2, 2, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4261 : Nat.Prime 4261 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2352073 : Nat.Prime 2352073 := 
  lucas 5 [2, 2, 2, 3, 23, 4261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr4261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52013742323 : Nat.Prime 52013742323 := 
  lucas 2 [2, 11057, 2352073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11057, pr2352073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86831169282850903 : PrimeCert.Good 11 86831169282850903 :=
  fun _ => ⟨8, by decide, by decide, success [3, 43, 12941, 52013742323] ⟨pr3, pr43, pr12941, pr52013742323, trivial⟩ (by decide +kernel)⟩
theorem item86837237638317583 : PrimeCert.Good 11 86837237638317583 :=
  composite 4397 (by decide +kernel)
theorem item86850086308925983 : PrimeCert.Good 11 86850086308925983 :=
  composite 59 (by decide +kernel)
theorem item86853337829099503 : PrimeCert.Good 11 86853337829099503 :=
  composite 379 (by decide +kernel)
theorem item86862521958972883 : PrimeCert.Good 11 86862521958972883 :=
  composite 17 (by decide +kernel)
theorem item86920663527380923 : PrimeCert.Good 11 86920663527380923 :=
  composite 47 (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr106591 : Nat.Prime 106591 := 
  lucas 3 [2, 3, 5, 11, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr639547 : Nat.Prime 639547 := 
  lucas 14 [2, 3, 106591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr106591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2558189 : Nat.Prime 2558189 := 
  lucas 2 [2, 2, 639547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr639547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr284833 : Nat.Prime 284833 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 23, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr23, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr169190803 : Nat.Prime 169190803 := 
  lucas 2 [2, 3, 3, 3, 11, 284833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr284833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item86997232278289231 : PrimeCert.Good 11 86997232278289231 :=
  fun _ => ⟨6, by decide, by decide, success [3, 67, 2558189, 169190803] ⟨pr3, pr67, pr2558189, pr169190803, trivial⟩ (by decide +kernel)⟩
theorem item87143611125092407 : PrimeCert.Good 11 87143611125092407 :=
  composite 26224879 (by decide +kernel)
theorem pr7573 : Nat.Prime 7573 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr78541 : Nat.Prime 78541 := 
  lucas 2 [2, 2, 3, 5, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr4884247 : Nat.Prime 4884247 := 
  lucas 3 [2, 3, 3, 3, 151, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr151, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29305483 : Nat.Prime 29305483 := 
  lucas 2 [2, 3, 4884247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4884247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item87153186669573103 : PrimeCert.Good 11 87153186669573103 :=
  fun _ => ⟨3, by decide, by decide, success [5, 7573, 78541, 29305483] ⟨pr5, pr7573, pr78541, pr29305483, trivial⟩ (by decide +kernel)⟩
theorem item87171758737630207 : PrimeCert.Good 11 87171758737630207 :=
  composite 37 (by decide +kernel)
theorem item87286052362304707 : PrimeCert.Good 11 87286052362304707 :=
  composite 67 (by decide +kernel)
theorem item87369868379191003 : PrimeCert.Good 11 87369868379191003 :=
  composite 127 (by decide +kernel)
theorem item87413298428570479 : PrimeCert.Good 11 87413298428570479 :=
  composite 199 (by decide +kernel)
theorem item87482975918728723 : PrimeCert.Good 11 87482975918728723 :=
  composite 349 (by decide +kernel)
theorem item87659474588738287 : PrimeCert.Good 11 87659474588738287 :=
  composite 2383 (by decide +kernel)
theorem item87715725399628279 : PrimeCert.Good 11 87715725399628279 :=
  composite 446387 (by decide +kernel)
theorem item87744303511034083 : PrimeCert.Good 11 87744303511034083 :=
  composite 347 (by decide +kernel)
theorem item87745047663985279 : PrimeCert.Good 11 87745047663985279 :=
  composite 619 (by decide +kernel)
theorem item87805369112522839 : PrimeCert.Good 11 87805369112522839 :=
  composite 1613 (by decide +kernel)
theorem item87888641617649023 : PrimeCert.Good 11 87888641617649023 :=
  composite 43 (by decide +kernel)
theorem item87888834985647031 : PrimeCert.Good 11 87888834985647031 :=
  composite 7 (by decide +kernel)
theorem item87891509618631223 : PrimeCert.Good 11 87891509618631223 :=
  composite 95385331 (by decide +kernel)
theorem item87896329182596383 : PrimeCert.Good 11 87896329182596383 :=
  composite 2797 (by decide +kernel)
theorem pr44623 : Nat.Prime 44623 := 
  lucas 5 [2, 3, 3, 37, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5623 : Nat.Prime 5623 := by norm_num
theorem pr33739 : Nat.Prime 33739 := 
  lucas 2 [2, 3, 5623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607303 : Nat.Prime 607303 := 
  lucas 3 [2, 3, 3, 33739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr33739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr101501 : Nat.Prime 101501 := 
  lucas 2 [2, 2, 5, 5, 5, 7, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr7, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3248033 : Nat.Prime 3248033 := 
  lucas 3 [2, 2, 2, 2, 2, 101501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr101501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88020660675210379 : PrimeCert.Good 11 88020660675210379 :=
  fun _ => ⟨1, by decide, by decide, success [44623, 607303, 3248033] ⟨pr44623, pr607303, pr3248033, trivial⟩ (by decide +kernel)⟩
theorem item88034407794037231 : PrimeCert.Good 11 88034407794037231 :=
  composite 37 (by decide +kernel)
theorem item88070380059651487 : PrimeCert.Good 11 88070380059651487 :=
  composite 113 (by decide +kernel)
theorem item88072076772654739 : PrimeCert.Good 11 88072076772654739 :=
  composite 347 (by decide +kernel)
theorem item88121998792582423 : PrimeCert.Good 11 88121998792582423 :=
  composite 31517 (by decide +kernel)
theorem item88126422662783383 : PrimeCert.Good 11 88126422662783383 :=
  composite 32971 (by decide +kernel)
theorem item88127485506074023 : PrimeCert.Good 11 88127485506074023 :=
  composite 67 (by decide +kernel)
theorem item88192929349764439 : PrimeCert.Good 11 88192929349764439 :=
  composite 23 (by decide +kernel)
theorem item88254397491381151 : PrimeCert.Good 11 88254397491381151 :=
  composite 197 (by decide +kernel)
theorem item88277138357641027 : PrimeCert.Good 11 88277138357641027 :=
  composite 157291237 (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137653 : Nat.Prime 137653 := 
  lucas 2 [2, 2, 3, 11471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1434911 : Nat.Prime 1434911 := 
  lucas 11 [2, 5, 43, 47, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr43, pr47, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29445462283662109 : Nat.Prime 29445462283662109 := 
  lucas 2 [2, 2, 3, 3, 41, 101, 137653, 1434911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr101, pr137653, pr1434911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88336386850986331 : PrimeCert.Good 11 88336386850986331 :=
  fun _ => ⟨2, by decide, by decide, success [3, 29445462283662109] ⟨pr3, pr29445462283662109, trivial⟩ (by decide +kernel)⟩
theorem item88376975003809087 : PrimeCert.Good 11 88376975003809087 :=
  composite 67 (by decide +kernel)
theorem item88458664073215687 : PrimeCert.Good 11 88458664073215687 :=
  composite 31 (by decide +kernel)
theorem item88460092759492231 : PrimeCert.Good 11 88460092759492231 :=
  composite 19 (by decide +kernel)
theorem item88533687198447187 : PrimeCert.Good 11 88533687198447187 :=
  composite 271 (by decide +kernel)
theorem item88559151057536587 : PrimeCert.Good 11 88559151057536587 :=
  composite 571 (by decide +kernel)
theorem item88580652206458651 : PrimeCert.Good 11 88580652206458651 :=
  composite 23 (by decide +kernel)
theorem item88602624111618187 : PrimeCert.Good 11 88602624111618187 :=
  composite 6324413 (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr125053 : Nat.Prime 125053 := 
  lucas 6 [2, 2, 3, 17, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14256043 : Nat.Prime 14256043 := 
  lucas 2 [2, 3, 19, 125053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr125053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr855362581 : Nat.Prime 855362581 := 
  lucas 2 [2, 2, 3, 5, 14256043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr14256043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item88610830670439331 : PrimeCert.Good 11 88610830670439331 :=
  fun _ => ⟨2, by decide, by decide, success [3, 29, 31, 71, 541, 855362581] ⟨pr3, pr29, pr31, pr71, pr541, pr855362581, trivial⟩ (by decide +kernel)⟩
theorem item88616683270053187 : PrimeCert.Good 11 88616683270053187 :=
  composite 17 (by decide +kernel)
theorem item88698633155077327 : PrimeCert.Good 11 88698633155077327 :=
  composite 451039 (by decide +kernel)
theorem item88725404221314739 : PrimeCert.Good 11 88725404221314739 :=
  composite 131 (by decide +kernel)
theorem item88864034749570879 : PrimeCert.Good 11 88864034749570879 :=
  composite 223 (by decide +kernel)
theorem item88873286895758203 : PrimeCert.Good 11 88873286895758203 :=
  composite 31 (by decide +kernel)
theorem item88941061321671283 : PrimeCert.Good 11 88941061321671283 :=
  composite 17 (by decide +kernel)
theorem item88954136704156651 : PrimeCert.Good 11 88954136704156651 :=
  composite 3889 (by decide +kernel)
theorem item88967439205972027 : PrimeCert.Good 11 88967439205972027 :=
  composite 251 (by decide +kernel)
theorem item89026759735651483 : PrimeCert.Good 11 89026759735651483 :=
  composite 59 (by decide +kernel)
theorem item89145088381261483 : PrimeCert.Good 11 89145088381261483 :=
  composite 17 (by decide +kernel)
theorem item89296044776050939 : PrimeCert.Good 11 89296044776050939 :=
  composite 1558643 (by decide +kernel)
theorem item89425738270877623 : PrimeCert.Good 11 89425738270877623 :=
  composite 439 (by decide +kernel)
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr5869 : Nat.Prime 5869 := by norm_num
theorem pr70429 : Nat.Prime 70429 := 
  lucas 10 [2, 2, 3, 5869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr2383627529317 : Nat.Prime 2383627529317 := 
  lucas 2 [2, 2, 3, 11, 113, 2269, 70429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr113, pr2269, pr70429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item89450390292679123 : PrimeCert.Good 11 89450390292679123 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 1787, 2383627529317] ⟨pr3, pr7, pr1787, pr2383627529317, trivial⟩ (by decide +kernel)⟩
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr503137 : Nat.Prime 503137 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 1747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr1747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr505777 : Nat.Prime 505777 := 
  lucas 10 [2, 2, 2, 2, 3, 41, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr41, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51403974734699 : Nat.Prime 51403974734699 := 
  lucas 2 [2, 101, 503137, 505777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr503137, pr505777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item89494320013111087 : PrimeCert.Good 11 89494320013111087 :=
  fun _ => ⟨7, by decide, by decide, success [1741, 51403974734699] ⟨pr1741, pr51403974734699, trivial⟩ (by decide +kernel)⟩
theorem item89545627155459427 : PrimeCert.Good 11 89545627155459427 :=
  composite 181 (by decide +kernel)
theorem item89606152473408187 : PrimeCert.Good 11 89606152473408187 :=
  composite 73 (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr3896484936169453 : Nat.Prime 3896484936169453 := 
  lucas 2 [2, 2, 3, 11, 47, 73, 389, 2741, 8069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr47, pr73, pr389, pr2741, pr8069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item89619153531897931 : PrimeCert.Good 11 89619153531897931 :=
  fun _ => ⟨9, by decide, by decide, success [23, 3896484936169453] ⟨pr23, pr3896484936169453, trivial⟩ (by decide +kernel)⟩
theorem item89672860578040279 : PrimeCert.Good 11 89672860578040279 :=
  composite 1283 (by decide +kernel)
theorem item89704675006279279 : PrimeCert.Good 11 89704675006279279 :=
  composite 23722903 (by decide +kernel)
theorem item89706201204065587 : PrimeCert.Good 11 89706201204065587 :=
  composite 23 (by decide +kernel)
theorem item89771174136398239 : PrimeCert.Good 11 89771174136398239 :=
  composite 41 (by decide +kernel)
theorem item89831656173902623 : PrimeCert.Good 11 89831656173902623 :=
  composite 6791 (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr15107 : Nat.Prime 15107 := 
  lucas 2 [2, 7, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr362569 : Nat.Prime 362569 := 
  lucas 23 [2, 2, 2, 3, 15107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr15107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8701657 : Nat.Prime 8701657 := 
  lucas 11 [2, 2, 2, 3, 362569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr362569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52209943 : Nat.Prime 52209943 := 
  lucas 5 [2, 3, 8701657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8701657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3989 : Nat.Prime 3989 := by norm_num
theorem pr47869 : Nat.Prime 47869 := 
  lucas 2 [2, 2, 3, 3989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr114789863 : Nat.Prime 114789863 := 
  lucas 5 [2, 11, 109, 47869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr109, pr47869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item89897583063117139 : PrimeCert.Good 11 89897583063117139 :=
  fun _ => ⟨2, by decide, by decide, success [3, 5, 52209943, 114789863] ⟨pr3, pr5, pr52209943, pr114789863, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [86222662653818023, 86239842069108823, 86240843537933239, 86242859327341879, 86274598797542131, 86323025898765079, 86324446406908123, 86428116204266923, 86441946666149887, 86461769546532151, 86523734613389227, 86557628662418239, 86590299957013087, 86653587411354751, 86666338615267303, 86674769817234523, 86831169282850903, 86837237638317583, 86850086308925983, 86853337829099503, 86862521958972883, 86920663527380923, 86997232278289231, 87143611125092407, 87153186669573103, 87171758737630207, 87286052362304707, 87369868379191003, 87413298428570479, 87482975918728723, 87659474588738287, 87715725399628279, 87744303511034083, 87745047663985279, 87805369112522839, 87888641617649023, 87888834985647031, 87891509618631223, 87896329182596383, 88020660675210379, 88034407794037231, 88070380059651487, 88072076772654739, 88121998792582423, 88126422662783383, 88127485506074023, 88192929349764439, 88254397491381151, 88277138357641027, 88336386850986331, 88376975003809087, 88458664073215687, 88460092759492231, 88533687198447187, 88559151057536587, 88580652206458651, 88602624111618187, 88610830670439331, 88616683270053187, 88698633155077327, 88725404221314739, 88864034749570879, 88873286895758203, 88941061321671283, 88954136704156651, 88967439205972027, 89026759735651483, 89145088381261483, 89296044776050939, 89425738270877623, 89450390292679123, 89494320013111087, 89545627155459427, 89606152473408187, 89619153531897931, 89672860578040279, 89704675006279279, 89706201204065587, 89771174136398239, 89831656173902623, 89897583063117139]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item86222662653818023 (
  cons item86239842069108823 (
  cons item86240843537933239 (
  cons item86242859327341879 (
  cons item86274598797542131 (
  cons item86323025898765079 (
  cons item86324446406908123 (
  cons item86428116204266923 (
  cons item86441946666149887 (
  cons item86461769546532151 (
  cons item86523734613389227 (
  cons item86557628662418239 (
  cons item86590299957013087 (
  cons item86653587411354751 (
  cons item86666338615267303 (
  cons item86674769817234523 (
  cons item86831169282850903 (
  cons item86837237638317583 (
  cons item86850086308925983 (
  cons item86853337829099503 (
  cons item86862521958972883 (
  cons item86920663527380923 (
  cons item86997232278289231 (
  cons item87143611125092407 (
  cons item87153186669573103 (
  cons item87171758737630207 (
  cons item87286052362304707 (
  cons item87369868379191003 (
  cons item87413298428570479 (
  cons item87482975918728723 (
  cons item87659474588738287 (
  cons item87715725399628279 (
  cons item87744303511034083 (
  cons item87745047663985279 (
  cons item87805369112522839 (
  cons item87888641617649023 (
  cons item87888834985647031 (
  cons item87891509618631223 (
  cons item87896329182596383 (
  cons item88020660675210379 (
  cons item88034407794037231 (
  cons item88070380059651487 (
  cons item88072076772654739 (
  cons item88121998792582423 (
  cons item88126422662783383 (
  cons item88127485506074023 (
  cons item88192929349764439 (
  cons item88254397491381151 (
  cons item88277138357641027 (
  cons item88336386850986331 (
  cons item88376975003809087 (
  cons item88458664073215687 (
  cons item88460092759492231 (
  cons item88533687198447187 (
  cons item88559151057536587 (
  cons item88580652206458651 (
  cons item88602624111618187 (
  cons item88610830670439331 (
  cons item88616683270053187 (
  cons item88698633155077327 (
  cons item88725404221314739 (
  cons item88864034749570879 (
  cons item88873286895758203 (
  cons item88941061321671283 (
  cons item88954136704156651 (
  cons item88967439205972027 (
  cons item89026759735651483 (
  cons item89145088381261483 (
  cons item89296044776050939 (
  cons item89425738270877623 (
  cons item89450390292679123 (
  cons item89494320013111087 (
  cons item89545627155459427 (
  cons item89606152473408187 (
  cons item89619153531897931 (
  cons item89672860578040279 (
  cons item89704675006279279 (
  cons item89706201204065587 (
  cons item89771174136398239 (
  cons item89831656173902623 (
  cons item89897583063117139 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b27
