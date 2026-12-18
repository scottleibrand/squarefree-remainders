import Extra
namespace Sieve.Check15b21
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr8017 : Nat.Prime 8017 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr8693 : Nat.Prime 8693 := by norm_num
theorem pr17387 : Nat.Prime 17387 := 
  lucas 2 [2, 8693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr26234618369 : Nat.Prime 26234618369 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 421, 17387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr421, pr17387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item512556993726433303 : Extra.Classified 512556993726433303 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [2437, 8017, 26234618369] ⟨pr2437, pr8017, pr26234618369, trivial⟩ (by decide +kernel)⟩
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr127877 : Nat.Prime 127877 := 
  lucas 2 [2, 2, 7, 4567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr4567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19993 : Nat.Prime 19993 := 
  lucas 10 [2, 2, 2, 3, 7, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr719749 : Nat.Prime 719749 := 
  lucas 2 [2, 2, 3, 3, 19993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8636989 : Nat.Prime 8636989 := 
  lucas 2 [2, 2, 3, 719749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr719749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr259109671 : Nat.Prime 259109671 := 
  lucas 3 [2, 3, 5, 8636989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr8636989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr802203541417 : Nat.Prime 802203541417 := 
  lucas 5 [2, 2, 2, 3, 3, 43, 259109671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr43, pr259109671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item512916911328924929 : Extra.Classified 512916911328924929 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 127877, 802203541417] ⟨pr5, pr127877, pr802203541417, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr4055394097 : Nat.Prime 4055394097 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 13, 1451, 1493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr1451, pr1493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24332364583 : Nat.Prime 24332364583 := 
  lucas 3 [2, 3, 4055394097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4055394097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr911 : Nat.Prime 911 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2527013391402883 : Nat.Prime 2527013391402883 := 
  lucas 5 [2, 3, 19, 911, 24332364583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr911, pr24332364583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item512983718454785377 : Extra.Classified 512983718454785377 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 29, 2527013391402883] ⟨pr7, pr29, pr2527013391402883, trivial⟩ (by decide +kernel)⟩
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr35977 : Nat.Prime 35977 := 
  lucas 10 [2, 2, 2, 3, 1499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr182579 : Nat.Prime 182579 := 
  lucas 2 [2, 11, 43, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr43, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr365159 : Nat.Prime 365159 := 
  lucas 7 [2, 182579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr182579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr10799 : Nat.Prime 10799 := 
  lucas 19 [2, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr3261299 : Nat.Prime 3261299 := 
  lucas 2 [2, 151, 10799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr10799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6522599 : Nat.Prime 6522599 := 
  lucas 13 [2, 3261299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3261299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13045199 : Nat.Prime 13045199 := 
  lucas 13 [2, 6522599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6522599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item514137070281538867 : Extra.Classified 514137070281538867 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 35977, 365159, 13045199] ⟨pr3, pr35977, pr365159, pr13045199, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr16843 : Nat.Prime 16843 := 
  lucas 2 [2, 3, 7, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2290649 : Nat.Prime 2290649 := 
  lucas 3 [2, 2, 2, 17, 16843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr16843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr114925483 : Nat.Prime 114925483 := 
  lucas 3 [2, 3, 3, 7, 7, 229, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr7, pr229, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item514661457995057081 : Extra.Classified 514661457995057081 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 17, 23, 2290649, 114925483] ⟨pr5, pr17, pr23, pr2290649, pr114925483, trivial⟩ (by decide +kernel)⟩
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr31337 : Nat.Prime 31337 := 
  lucas 3 [2, 2, 2, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr626741 : Nat.Prime 626741 := 
  lucas 2 [2, 2, 5, 31337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16295267 : Nat.Prime 16295267 := 
  lucas 2 [2, 13, 626741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr626741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6823 : Nat.Prime 6823 := by norm_num
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr6319544477 : Nat.Prime 6319544477 := 
  lucas 2 [2, 2, 7, 19, 1741, 6823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr1741, pr6823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item514893322855451803 : Extra.Classified 514893322855451803 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 16295267, 6319544477] ⟨pr5, pr16295267, pr6319544477, trivial⟩ (by decide +kernel)⟩
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr11779 : Nat.Prime 11779 := 
  lucas 2 [2, 3, 13, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4391 : Nat.Prime 4391 := by norm_num
theorem pr26347 : Nat.Prime 26347 := 
  lucas 3 [2, 3, 4391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105389 : Nat.Prime 105389 := 
  lucas 2 [2, 2, 26347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr26347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130411 : Nat.Prime 130411 := 
  lucas 2 [2, 3, 3, 3, 3, 5, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2086577 : Nat.Prime 2086577 := 
  lucas 3 [2, 2, 2, 2, 130411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr130411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item515455523481364769 : Extra.Classified 515455523481364769 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [199, 11779, 105389, 2086577] ⟨pr199, pr11779, pr105389, pr2086577, trivial⟩ (by decide +kernel)⟩
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr94483 : Nat.Prime 94483 := 
  lucas 2 [2, 3, 3, 29, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr1239683476033 : Nat.Prime 1239683476033 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 2531, 94483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr2531, pr94483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66942907705783 : Nat.Prime 66942907705783 := 
  lucas 5 [2, 3, 3, 3, 1239683476033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1239683476033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item515527332242236931 : Extra.Classified 515527332242236931 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 151, 66942907705783] ⟨pr3, pr17, pr151, pr66942907705783, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr4813 : Nat.Prime 4813 := by norm_num
theorem pr779707 : Nat.Prime 779707 := 
  lucas 3 [2, 3, 3, 3, 3, 4813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr4813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7797071 : Nat.Prime 7797071 := 
  lucas 7 [2, 5, 779707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr779707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15594143 : Nat.Prime 15594143 := 
  lucas 5 [2, 7797071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7797071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3734079917923 : Nat.Prime 3734079917923 := 
  lucas 2 [2, 3, 3, 53, 251, 15594143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr53, pr251, pr15594143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr978328938495827 : Nat.Prime 978328938495827 := 
  lucas 2 [2, 131, 3734079917923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr131, pr3734079917923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item515579350587300833 : Extra.Classified 515579350587300833 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [17, 31, 978328938495827] ⟨pr17, pr31, pr978328938495827, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr47581 : Nat.Prime 47581 := 
  lucas 2 [2, 2, 3, 5, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1486957 : Nat.Prime 1486957 := 
  lucas 2 [2, 2, 3, 17, 37, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr37, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr280463 : Nat.Prime 280463 := 
  lucas 5 [2, 7, 13, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7292039 : Nat.Prime 7292039 := 
  lucas 23 [2, 13, 280463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr280463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item515918329501103671 : Extra.Classified 515918329501103671 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [47581, 1486957, 7292039] ⟨pr47581, pr1486957, pr7292039, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr109569247859 : Nat.Prime 109569247859 := 
  lucas 6 [2, 7, 17, 61, 151, 151, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr61, pr151, pr151, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11833478768773 : Nat.Prime 11833478768773 := 
  lucas 5 [2, 2, 3, 3, 3, 109569247859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr109569247859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item516140843457576037 : Extra.Classified 516140843457576037 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 31, 67, 11833478768773] ⟨pr3, pr7, pr31, pr67, pr11833478768773, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1409 : Nat.Prime 1409 := by norm_num
theorem pr11273 : Nat.Prime 11273 := 
  lucas 3 [2, 2, 2, 1409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4583 : Nat.Prime 4583 := by norm_num
theorem pr1734353857 : Nat.Prime 1734353857 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 73, 4583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr73, pr4583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item516840493177023131 : Extra.Classified 516840493177023131 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 17, 311, 11273, 1734353857] ⟨pr5, pr17, pr311, pr11273, pr1734353857, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr54577 : Nat.Prime 54577 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr3527 : Nat.Prime 3527 := by norm_num
theorem pr24787757 : Nat.Prime 24787757 := 
  lucas 2 [2, 2, 7, 251, 3527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr251, pr3527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr500464813831 : Nat.Prime 500464813831 := 
  lucas 6 [2, 3, 5, 673, 24787757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr673, pr24787757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item518963494744635509 : Extra.Classified 518963494744635509 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [19, 54577, 500464813831] ⟨pr19, pr54577, pr500464813831, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr15436411 : Nat.Prime 15436411 := 
  lucas 3 [2, 3, 5, 11, 29, 1613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr29, pr1613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4327 : Nat.Prime 4327 := by norm_num
theorem pr69396427 : Nat.Prime 69396427 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 3, 11, 4327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr11, pr4327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item519547408015204237 : Extra.Classified 519547408015204237 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 97, 15436411, 69396427] ⟨pr5, pr97, pr15436411, pr69396427, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr242258171 : Nat.Prime 242258171 := 
  lucas 7 [2, 5, 7, 11, 19, 29, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr11, pr19, pr29, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr484516343 : Nat.Prime 484516343 := 
  lucas 5 [2, 242258171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr242258171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr40237 : Nat.Prime 40237 := 
  lucas 6 [2, 2, 3, 7, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1072637947 : Nat.Prime 1072637947 := 
  lucas 2 [2, 3, 3, 1481, 40237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1481, pr40237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item519710615443467949 : Extra.Classified 519710615443467949 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [484516343, 1072637947] ⟨pr484516343, pr1072637947, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr176153 : Nat.Prime 176153 := 
  lucas 3 [2, 2, 2, 97, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr97, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58735047097 : Nat.Prime 58735047097 := 
  lucas 5 [2, 2, 2, 3, 3, 11, 421, 176153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr421, pr176153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17863 : Nat.Prime 17863 := 
  lucas 6 [2, 3, 13, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71453 : Nat.Prime 71453 := 
  lucas 2 [2, 2, 17863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr142907 : Nat.Prime 142907 := 
  lucas 2 [2, 71453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16787298750981959 : Nat.Prime 16787298750981959 := 
  lucas 7 [2, 142907, 58735047097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr142907, pr58735047097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item520406261280442777 : Extra.Classified 520406261280442777 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 16787298750981959] ⟨pr31, pr16787298750981959, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr56269 : Nat.Prime 56269 := 
  lucas 2 [2, 2, 3, 3, 3, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr4668721 : Nat.Prime 4668721 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 7, 7, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr7, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4609934388681053 : Nat.Prime 4609934388681053 := 
  lucas 2 [2, 2, 41, 107, 56269, 4668721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr107, pr56269, pr4668721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item520922585920975373 : Extra.Classified 520922585920975373 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [113, 4609934388681053] ⟨pr113, pr4609934388681053, trivial⟩ (by decide +kernel)⟩
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr131059 : Nat.Prime 131059 := 
  lucas 2 [2, 3, 3, 3, 3, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr236017 : Nat.Prime 236017 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 11, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8024579 : Nat.Prime 8024579 := 
  lucas 2 [2, 17, 236017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr236017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr567963652463 : Nat.Prime 567963652463 := 
  lucas 5 [2, 43, 823, 8024579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr823, pr8024579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item521057238297038221 : Extra.Classified 521057238297038221 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 131059, 567963652463] ⟨pr7, pr131059, pr567963652463, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr16127 : Nat.Prime 16127 := 
  lucas 5 [2, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr456763 : Nat.Prime 456763 := 
  lucas 2 [2, 3, 269, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr269, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr703415021 : Nat.Prime 703415021 := 
  lucas 3 [2, 2, 5, 7, 11, 456763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr456763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149123984453 : Nat.Prime 149123984453 := 
  lucas 2 [2, 2, 53, 703415021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr703415021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item521868181908360323 : Extra.Classified 521868181908360323 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 31, 16127, 149123984453] ⟨pr7, pr31, pr16127, pr149123984453, trivial⟩ (by decide +kernel)⟩
theorem pr20593 : Nat.Prime 20593 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr18803 : Nat.Prime 18803 := 
  lucas 5 [2, 7, 17, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr104521394581899439 : Nat.Prime 104521394581899439 := 
  lucas 3 [2, 3, 11, 13, 197, 1597, 18803, 20593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr197, pr1597, pr18803, pr20593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item522606972909497323 : Extra.Classified 522606972909497323 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 104521394581899439] ⟨pr5, pr104521394581899439, trivial⟩ (by decide +kernel)⟩
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr3163 : Nat.Prime 3163 := by norm_num
theorem pr12653 : Nat.Prime 12653 := 
  lucas 2 [2, 2, 3163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25307 : Nat.Prime 25307 := 
  lucas 2 [2, 12653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr12653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr511358499174953 : Nat.Prime 511358499174953 := 
  lucas 5 [2, 2, 2, 11, 13, 29, 751, 811, 25307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr29, pr751, pr811, pr25307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item523119744655977431 : Extra.Classified 523119744655977431 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 11, 31, 511358499174953] ⟨pr3, pr11, pr31, pr511358499174953, trivial⟩ (by decide +kernel)⟩
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr43103 : Nat.Prime 43103 := 
  lucas 5 [2, 23, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161205221 : Nat.Prime 161205221 := 
  lucas 2 [2, 2, 5, 11, 17, 43103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr17, pr43103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr13457 : Nat.Prime 13457 := 
  lucas 3 [2, 2, 2, 2, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1082992447 : Nat.Prime 1082992447 := 
  lucas 5 [2, 3, 3, 17, 263, 13457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr263, pr13457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item523752110279897377 : Extra.Classified 523752110279897377 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 161205221, 1082992447] ⟨pr3, pr161205221, pr1082992447, trivial⟩ (by decide +kernel)⟩
theorem pr4549 : Nat.Prime 4549 := by norm_num
theorem pr81883 : Nat.Prime 81883 := 
  lucas 3 [2, 3, 3, 4549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr68897 : Nat.Prime 68897 := 
  lucas 3 [2, 2, 2, 2, 2, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4133821 : Nat.Prime 4133821 := 
  lucas 2 [2, 2, 3, 5, 68897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr68897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr916244889367 : Nat.Prime 916244889367 := 
  lucas 3 [2, 3, 17, 41, 53, 4133821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr41, pr53, pr4133821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item525174161932270523 : Extra.Classified 525174161932270523 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 81883, 916244889367] ⟨pr7, pr81883, pr916244889367, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr207523 : Nat.Prime 207523 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2075231 : Nat.Prime 2075231 := 
  lucas 7 [2, 5, 207523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr207523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item525371472440615459 : Extra.Classified 525371472440615459 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 53, 313, 823, 883, 2075231] ⟨pr3, pr7, pr53, pr313, pr823, pr883, pr2075231, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [512556993726433303, 512916911328924929, 512983718454785377, 514137070281538867, 514661457995057081, 514893322855451803, 515455523481364769, 515527332242236931, 515579350587300833, 515918329501103671, 516140843457576037, 516840493177023131, 518963494744635509, 519547408015204237, 519710615443467949, 520406261280442777, 520922585920975373, 521057238297038221, 521868181908360323, 522606972909497323, 523119744655977431, 523752110279897377, 525174161932270523, 525371472440615459]
theorem checked : Safe Extra.Classified entries :=
  cons item512556993726433303 (
  cons item512916911328924929 (
  cons item512983718454785377 (
  cons item514137070281538867 (
  cons item514661457995057081 (
  cons item514893322855451803 (
  cons item515455523481364769 (
  cons item515527332242236931 (
  cons item515579350587300833 (
  cons item515918329501103671 (
  cons item516140843457576037 (
  cons item516840493177023131 (
  cons item518963494744635509 (
  cons item519547408015204237 (
  cons item519710615443467949 (
  cons item520406261280442777 (
  cons item520922585920975373 (
  cons item521057238297038221 (
  cons item521868181908360323 (
  cons item522606972909497323 (
  cons item523119744655977431 (
  cons item523752110279897377 (
  cons item525174161932270523 (
  cons item525371472440615459 (nil))))))))))))))))))))))))
end Sieve.Check15b21
