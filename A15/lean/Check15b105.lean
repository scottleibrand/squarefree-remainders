import Extra
namespace Sieve.Check15b105
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr27935749 : Nat.Prime 27935749 := 
  lucas 2 [2, 2, 3, 3, 691, 1123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr691, pr1123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr17477 : Nat.Prime 17477 := 
  lucas 2 [2, 2, 17, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr4608920324977121 : Nat.Prime 4608920324977121 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 59, 17477, 27935749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr59, pr17477, pr27935749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1755998643816285149 : Extra.Classified 1755998643816285149 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 127, 4608920324977121] ⟨pr3, pr127, pr4608920324977121, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr4363 : Nat.Prime 4363 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr95987 : Nat.Prime 95987 := 
  lucas 2 [2, 11, 4363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr8062909 : Nat.Prime 8062909 := 
  lucas 2 [2, 2, 3, 7, 95987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr95987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr311586151 : Nat.Prime 311586151 := 
  lucas 3 [2, 3, 5, 5, 29, 83, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr29, pr83, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1756091256040108073 : Extra.Classified 1756091256040108073 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 233, 8062909, 311586151] ⟨pr3, pr233, pr8062909, pr311586151, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr64969 : Nat.Prime 64969 := 
  lucas 13 [2, 2, 2, 3, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr15889 : Nat.Prime 15889 := 
  lucas 21 [2, 2, 2, 2, 3, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr198644279 : Nat.Prime 198644279 := 
  lucas 7 [2, 7, 19, 47, 15889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr47, pr15889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1756171682532241123 : Extra.Classified 1756171682532241123 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 67, 677, 64969, 198644279] ⟨pr3, pr67, pr677, pr64969, pr198644279, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr5531 : Nat.Prime 5531 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr13344641 : Nat.Prime 13344641 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 5, 29, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr29, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr319150434157 : Nat.Prime 319150434157 := 
  lucas 2 [2, 2, 3, 1993, 13344641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1993, pr13344641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1756394946065756189 : Extra.Classified 1756394946065756189 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 199, 5531, 319150434157] ⟨pr5, pr199, pr5531, pr319150434157, trivial⟩ (by decide +kernel)⟩
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr208036651 : Nat.Prime 208036651 := 
  lucas 2 [2, 3, 5, 5, 17, 17, 4799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr17, pr17, pr4799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr136751 : Nat.Prime 136751 := 
  lucas 31 [2, 5, 5, 5, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1688601349 : Nat.Prime 1688601349 := 
  lucas 2 [2, 2, 3, 3, 7, 7, 7, 136751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr7, pr136751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1756454847600211123 : Extra.Classified 1756454847600211123 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 208036651, 1688601349] ⟨pr5, pr208036651, pr1688601349, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5881 : Nat.Prime 5881 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr5387 : Nat.Prime 5387 := by norm_num
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr8468137747 : Nat.Prime 8468137747 := 
  lucas 3 [2, 3, 3, 23, 3797, 5387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr3797, pr5387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9636740756087 : Nat.Prime 9636740756087 := 
  lucas 5 [2, 569, 8468137747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr569, pr8468137747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1756883843982977089 : Extra.Classified 1756883843982977089 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [31, 5881, 9636740756087] ⟨pr31, pr5881, pr9636740756087, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr10739 : Nat.Prime 10739 := 
  lucas 6 [2, 7, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr215381 : Nat.Prime 215381 := 
  lucas 3 [2, 2, 5, 11, 11, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr11, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr102547 : Nat.Prime 102547 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr253291091 : Nat.Prime 253291091 := 
  lucas 2 [2, 5, 13, 19, 102547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr19, pr102547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1757569068259607639 : Extra.Classified 1757569068259607639 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 10739, 215381, 253291091] ⟨pr3, pr10739, pr215381, pr253291091, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr3061 : Nat.Prime 3061 := by norm_num
theorem pr367321 : Nat.Prime 367321 := 
  lucas 7 [2, 2, 2, 3, 5, 3061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr3061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr609641194417 : Nat.Prime 609641194417 := 
  lucas 5 [2, 2, 2, 2, 3, 71, 487, 367321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr71, pr487, pr367321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1758048526911671023 : Extra.Classified 1758048526911671023 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [37, 59, 1321, 609641194417] ⟨pr37, pr59, pr1321, pr609641194417, trivial⟩ (by decide +kernel)⟩
theorem pr7013 : Nat.Prime 7013 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr13759507 : Nat.Prime 13759507 := 
  lucas 2 [2, 3, 3, 109, 7013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr109, pr7013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3453589 : Nat.Prime 3453589 := 
  lucas 6 [2, 2, 3, 3, 23, 43, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr23, pr43, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18503 : Nat.Prime 18503 := 
  lucas 5 [2, 11, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1758513352855174739 : Nat.Prime 1758513352855174739 := 
  lucas 2 [2, 18503, 3453589, 13759507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr18503, pr3453589, pr13759507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1758513352855174771 : Extra.Classified 1758513352855174771 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1758513352855174739] ⟨pr1758513352855174739, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr39239 : Nat.Prime 39239 := 
  lucas 7 [2, 23, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9239 : Nat.Prime 9239 := by norm_num
theorem pr13803067 : Nat.Prime 13803067 := 
  lucas 2 [2, 3, 3, 83, 9239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr83, pr9239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1758579632193973709 : Extra.Classified 1758579632193973709 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 401, 2699, 39239, 13803067] ⟨pr3, pr401, pr2699, pr39239, pr13803067, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr58109 : Nat.Prime 58109 := 
  lucas 2 [2, 2, 73, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr20389 : Nat.Prime 20389 := 
  lucas 6 [2, 2, 3, 1699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr10103670022573 : Nat.Prime 10103670022573 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 347, 1889, 20389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr347, pr1889, pr20389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1761342484025083387 : Extra.Classified 1761342484025083387 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 58109, 10103670022573] ⟨pr3, pr58109, pr10103670022573, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr59921 : Nat.Prime 59921 := 
  lucas 3 [2, 2, 2, 2, 5, 7, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr7, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr51971 : Nat.Prime 51971 := 
  lucas 2 [2, 5, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr17863 : Nat.Prime 17863 := 
  lucas 6 [2, 3, 13, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107689524869 : Nat.Prime 107689524869 := 
  lucas 2 [2, 2, 29, 17863, 51971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr17863, pr51971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1761631877371370789 : Extra.Classified 1761631877371370789 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 13, 59921, 107689524869] ⟨pr3, pr7, pr13, pr59921, pr107689524869, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr38669 : Nat.Prime 38669 := 
  lucas 2 [2, 2, 7, 1381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42303887 : Nat.Prime 42303887 := 
  lucas 5 [2, 547, 38669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr547, pr38669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr1000249 : Nat.Prime 1000249 := 
  lucas 11 [2, 2, 2, 3, 71, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr71, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12002989 : Nat.Prime 12002989 := 
  lucas 2 [2, 2, 3, 1000249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1000249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8330074367 : Nat.Prime 8330074367 := 
  lucas 5 [2, 347, 12002989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr347, pr12002989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1761972623615822773 : Extra.Classified 1761972623615822773 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 42303887, 8330074367] ⟨pr5, pr42303887, pr8330074367, trivial⟩ (by decide +kernel)⟩
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr235397 : Nat.Prime 235397 := 
  lucas 2 [2, 2, 7, 7, 1201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr1201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4583 : Nat.Prime 4583 := by norm_num
theorem pr3739 : Nat.Prime 3739 := by norm_num
theorem pr14957 : Nat.Prime 14957 := 
  lucas 2 [2, 2, 3739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119657 : Nat.Prime 119657 := 
  lucas 3 [2, 2, 2, 14957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr14957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr352412689719928111 : Nat.Prime 352412689719928111 := 
  lucas 3 [2, 3, 5, 7, 13, 4583, 119657, 235397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr13, pr4583, pr119657, pr235397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1762063448599640587 : Extra.Classified 1762063448599640587 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 352412689719928111] ⟨pr5, pr352412689719928111, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr31513 : Nat.Prime 31513 := 
  lucas 7 [2, 2, 2, 3, 13, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr5639 : Nat.Prime 5639 := by norm_num
theorem pr1213907531 : Nat.Prime 1213907531 := 
  lucas 7 [2, 5, 11, 19, 103, 5639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr19, pr103, pr5639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7283445187 : Nat.Prime 7283445187 := 
  lucas 3 [2, 3, 1213907531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1213907531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1762508715598332157 : Extra.Classified 1762508715598332157 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 1097, 31513, 7283445187] ⟨pr7, pr1097, pr31513, pr7283445187, trivial⟩ (by decide +kernel)⟩
theorem pr14951 : Nat.Prime 14951 := 
  lucas 19 [2, 5, 5, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr4610651 : Nat.Prime 4610651 := 
  lucas 2 [2, 5, 5, 11, 83, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr11, pr83, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83942670891694529 : Nat.Prime 83942670891694529 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 53, 359, 14951, 4610651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr53, pr359, pr14951, pr4610651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1762796088725586133 : Extra.Classified 1762796088725586133 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 83942670891694529] ⟨pr3, pr7, pr83942670891694529, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1951 : Nat.Prime 1951 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr44987 : Nat.Prime 44987 := 
  lucas 2 [2, 83, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr10433 : Nat.Prime 10433 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125197 : Nat.Prime 125197 := 
  lucas 2 [2, 2, 3, 10433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr10433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5007881 : Nat.Prime 5007881 := 
  lucas 6 [2, 2, 2, 5, 125197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr125197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1762994528909390191 : Extra.Classified 1762994528909390191 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 191, 1951, 44987, 5007881] ⟨pr3, pr7, pr191, pr1951, pr44987, pr5007881, trivial⟩ (by decide +kernel)⟩
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr15017 : Nat.Prime 15017 := 
  lucas 3 [2, 2, 2, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18461 : Nat.Prime 18461 := 
  lucas 2 [2, 2, 5, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15031167733 : Nat.Prime 15031167733 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 7, 359, 18461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr359, pr18461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39141160776733 : Nat.Prime 39141160776733 := 
  lucas 2 [2, 2, 3, 7, 31, 15031167733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31, pr15031167733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1763348434152598399 : Extra.Classified 1763348434152598399 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 15017, 39141160776733] ⟨pr3, pr15017, pr39141160776733, trivial⟩ (by decide +kernel)⟩
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr21701 : Nat.Prime 21701 := 
  lucas 2 [2, 2, 5, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr260413 : Nat.Prime 260413 := 
  lucas 2 [2, 2, 3, 21701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr21701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1041653 : Nat.Prime 1041653 := 
  lucas 2 [2, 2, 260413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr260413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12849831409 : Nat.Prime 12849831409 := 
  lucas 11 [2, 2, 2, 2, 3, 257, 1041653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr257, pr1041653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88176545415407903 : Nat.Prime 88176545415407903 := 
  lucas 5 [2, 19, 89, 2029, 12849831409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr89, pr2029, pr12849831409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1763530908308158061 : Nat.Prime 1763530908308158061 := 
  lucas 2 [2, 2, 5, 88176545415407903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr88176545415407903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1763530908308158189 : Extra.Classified 1763530908308158189 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [1763530908308158061] ⟨pr1763530908308158061, trivial⟩ (by decide +kernel)⟩
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr41357 : Nat.Prime 41357 := 
  lucas 2 [2, 2, 7, 7, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr7823 : Nat.Prime 7823 := by norm_num
theorem pr15647 : Nat.Prime 15647 := 
  lucas 5 [2, 7823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37062203963 : Nat.Prime 37062203963 := 
  lucas 2 [2, 7, 89, 1901, 15647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr89, pr1901, pr15647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1764231586261757953 : Extra.Classified 1764231586261757953 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1151, 41357, 37062203963] ⟨pr1151, pr41357, pr37062203963, trivial⟩ (by decide +kernel)⟩
theorem pr3217 : Nat.Prime 3217 := by norm_num
theorem pr2833 : Nat.Prime 2833 := by norm_num
theorem pr84991 : Nat.Prime 84991 := 
  lucas 3 [2, 3, 5, 2833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr2833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1359857 : Nat.Prime 1359857 := 
  lucas 3 [2, 2, 2, 2, 84991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr84991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8749319939 : Nat.Prime 8749319939 := 
  lucas 2 [2, 3217, 1359857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3217, pr1359857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69994559513 : Nat.Prime 69994559513 := 
  lucas 3 [2, 2, 2, 8749319939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr8749319939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4619640927859 : Nat.Prime 4619640927859 := 
  lucas 2 [2, 3, 11, 69994559513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr69994559513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1385892278357701 : Nat.Prime 1385892278357701 := 
  lucas 10 [2, 2, 3, 5, 5, 4619640927859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr4619640927859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1764240870349369757 : Extra.Classified 1764240870349369757 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [19, 67, 1385892278357701] ⟨pr19, pr67, pr1385892278357701, trivial⟩ (by decide +kernel)⟩
theorem pr52361 : Nat.Prime 52361 := 
  lucas 6 [2, 2, 2, 5, 7, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2199163 : Nat.Prime 2199163 := 
  lucas 3 [2, 3, 7, 52361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr52361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr7549 : Nat.Prime 7549 := by norm_num
theorem pr1232902681 : Nat.Prime 1232902681 := 
  lucas 11 [2, 2, 2, 3, 5, 1361, 7549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1361, pr7549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1765091427085058017 : Extra.Classified 1765091427085058017 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 2199163, 1232902681] ⟨pr3, pr7, pr31, pr2199163, pr1232902681, trivial⟩ (by decide +kernel)⟩
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr3157991 : Nat.Prime 3157991 := 
  lucas 7 [2, 5, 11, 19, 1511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr19, pr1511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6315983 : Nat.Prime 6315983 := 
  lucas 5 [2, 3157991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3157991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr10069 : Nat.Prime 10069 := 
  lucas 2 [2, 2, 3, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120829 : Nat.Prime 120829 := 
  lucas 2 [2, 2, 3, 10069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr10069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr45280974090421939 : Nat.Prime 45280974090421939 := 
  lucas 7 [2, 3, 11, 29, 31, 120829, 6315983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr31, pr120829, pr6315983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1765957989526455629 : Extra.Classified 1765957989526455629 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 13, 45280974090421939] ⟨pr3, pr13, pr45280974090421939, trivial⟩ (by decide +kernel)⟩
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr160074199 : Nat.Prime 160074199 := 
  lucas 3 [2, 3, 3, 3, 47, 59, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr47, pr59, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6711591015673 : Nat.Prime 6711591015673 := 
  lucas 5 [2, 2, 2, 3, 1747, 160074199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1747, pr160074199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr588942111625305751 : Nat.Prime 588942111625305751 := 
  lucas 3 [2, 3, 3, 3, 5, 5, 5, 13, 6711591015673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr5, pr13, pr6711591015673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1766826334875917317 : Extra.Classified 1766826334875917317 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 588942111625305751] ⟨pr3, pr588942111625305751, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1755998643816285149, 1756091256040108073, 1756171682532241123, 1756394946065756189, 1756454847600211123, 1756883843982977089, 1757569068259607639, 1758048526911671023, 1758513352855174771, 1758579632193973709, 1761342484025083387, 1761631877371370789, 1761972623615822773, 1762063448599640587, 1762508715598332157, 1762796088725586133, 1762994528909390191, 1763348434152598399, 1763530908308158189, 1764231586261757953, 1764240870349369757, 1765091427085058017, 1765957989526455629, 1766826334875917317]
theorem checked : Safe Extra.Classified entries :=
  cons item1755998643816285149 (
  cons item1756091256040108073 (
  cons item1756171682532241123 (
  cons item1756394946065756189 (
  cons item1756454847600211123 (
  cons item1756883843982977089 (
  cons item1757569068259607639 (
  cons item1758048526911671023 (
  cons item1758513352855174771 (
  cons item1758579632193973709 (
  cons item1761342484025083387 (
  cons item1761631877371370789 (
  cons item1761972623615822773 (
  cons item1762063448599640587 (
  cons item1762508715598332157 (
  cons item1762796088725586133 (
  cons item1762994528909390191 (
  cons item1763348434152598399 (
  cons item1763530908308158189 (
  cons item1764231586261757953 (
  cons item1764240870349369757 (
  cons item1765091427085058017 (
  cons item1765957989526455629 (
  cons item1766826334875917317 (nil))))))))))))))))))))))))
end Sieve.Check15b105
