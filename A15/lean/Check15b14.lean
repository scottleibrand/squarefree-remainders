import Extra
namespace Sieve.Check15b14
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr8831 : Nat.Prime 8831 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr90149 : Nat.Prime 90149 := 
  lucas 2 [2, 2, 31, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1081789 : Nat.Prime 1081789 := 
  lucas 2 [2, 2, 3, 90149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr90149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item414889959844823899 : Extra.Classified 414889959844823899 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 67, 79, 547, 8831, 1081789] ⟨pr3, pr5, pr67, pr79, pr547, pr8831, pr1081789, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr4073 : Nat.Prime 4073 := by norm_num
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr42787 : Nat.Prime 42787 := 
  lucas 5 [2, 3, 3, 2377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1979413 : Nat.Prime 1979413 := 
  lucas 6 [2, 2, 3, 17, 31, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr31, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr340459037 : Nat.Prime 340459037 := 
  lucas 2 [2, 2, 43, 1979413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr1979413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item415326032688368873 : Extra.Classified 415326032688368873 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 4073, 42787, 340459037] ⟨pr7, pr4073, pr42787, pr340459037, trivial⟩ (by decide +kernel)⟩
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr97525891 : Nat.Prime 97525891 := 
  lucas 2 [2, 3, 3, 3, 5, 7, 11, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr7, pr11, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr12748194367957 : Nat.Prime 12748194367957 := 
  lucas 2 [2, 2, 3, 3, 3631, 97525891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3631, pr97525891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76489166207743 : Nat.Prime 76489166207743 := 
  lucas 3 [2, 3, 12748194367957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12748194367957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item415718618339083333 : Extra.Classified 415718618339083333 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 1087, 76489166207743] ⟨pr5, pr1087, pr76489166207743, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr7238923513 : Nat.Prime 7238923513 := 
  lucas 5 [2, 2, 2, 3, 263, 463, 2477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr263, pr463, pr2477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr357704166471383 : Nat.Prime 357704166471383 := 
  lucas 5 [2, 31, 797, 7238923513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr797, pr7238923513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item416725353939161227 : Extra.Classified 416725353939161227 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 233, 357704166471383] ⟨pr5, pr233, pr357704166471383, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr16619 : Nat.Prime 16619 := 
  lucas 2 [2, 7, 1187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr293791 : Nat.Prime 293791 := 
  lucas 6 [2, 3, 5, 7, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39060101033 : Nat.Prime 39060101033 := 
  lucas 3 [2, 2, 2, 16619, 293791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr16619, pr293791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78120202067 : Nat.Prime 78120202067 := 
  lucas 2 [2, 39060101033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr39060101033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item417999093243334087 : Extra.Classified 417999093243334087 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [157, 173, 197, 78120202067] ⟨pr157, pr173, pr197, pr78120202067, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr1038187 : Nat.Prime 1038187 := 
  lucas 2 [2, 3, 3, 137, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr137, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10381871 : Nat.Prime 10381871 := 
  lucas 13 [2, 5, 1038187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1038187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr35507 : Nat.Prime 35507 := 
  lucas 2 [2, 41, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14557871 : Nat.Prime 14557871 := 
  lucas 22 [2, 5, 41, 35507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr35507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29115743 : Nat.Prime 29115743 := 
  lucas 5 [2, 14557871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14557871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139651460207560687 : Nat.Prime 139651460207560687 := 
  lucas 6 [2, 3, 7, 11, 10381871, 29115743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr10381871, pr29115743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item418954380622686157 : Extra.Classified 418954380622686157 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 139651460207560687] ⟨pr3, pr139651460207560687, trivial⟩ (by decide +kernel)⟩
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr196003 : Nat.Prime 196003 := 
  lucas 3 [2, 3, 3, 10889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr10889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr4621 : Nat.Prime 4621 := by norm_num
theorem pr101663 : Nat.Prime 101663 := 
  lucas 5 [2, 11, 4621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101828710691 : Nat.Prime 101828710691 := 
  lucas 6 [2, 5, 7, 41, 349, 101663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr41, pr349, pr101663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item419133388412931581 : Extra.Classified 419133388412931581 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 196003, 101828710691] ⟨pr3, pr7, pr196003, pr101828710691, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr3673 : Nat.Prime 3673 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr48767651 : Nat.Prime 48767651 := 
  lucas 2 [2, 5, 5, 31, 73, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr31, pr73, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item419180887041856283 : Extra.Classified 419180887041856283 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 47, 2371, 3673, 48767651] ⟨pr3, pr7, pr47, pr2371, pr3673, pr48767651, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr1055191 : Nat.Prime 1055191 := 
  lucas 6 [2, 3, 5, 17, 2069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr2069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr3622279 : Nat.Prime 3622279 := 
  lucas 13 [2, 3, 11, 71, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr71, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1456156159 : Nat.Prime 1456156159 := 
  lucas 3 [2, 3, 67, 3622279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr3622279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item419470744484984249 : Extra.Classified 419470744484984249 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 13, 1055191, 1456156159] ⟨pr3, pr7, pr13, pr1055191, pr1456156159, trivial⟩ (by decide +kernel)⟩
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr1414129 : Nat.Prime 1414129 := 
  lucas 11 [2, 2, 2, 2, 3, 17, 1733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr1733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr23301857 : Nat.Prime 23301857 := 
  lucas 3 [2, 2, 2, 2, 2, 269, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr269, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2283581987 : Nat.Prime 2283581987 := 
  lucas 2 [2, 7, 7, 23301857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr23301857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59373131663 : Nat.Prime 59373131663 := 
  lucas 5 [2, 13, 2283581987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr2283581987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item419806336527333659 : Extra.Classified 419806336527333659 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 1414129, 59373131663] ⟨pr5, pr1414129, pr59373131663, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr8790757 : Nat.Prime 8790757 := 
  lucas 2 [2, 2, 3, 13, 37, 1523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr37, pr1523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr26417 : Nat.Prime 26417 := 
  lucas 3 [2, 2, 2, 2, 13, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6151 : Nat.Prime 6151 := by norm_num
theorem pr2274873539 : Nat.Prime 2274873539 := 
  lucas 2 [2, 7, 6151, 26417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6151, pr26417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item419955070228660507 : Extra.Classified 419955070228660507 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 8790757, 2274873539] ⟨pr3, pr7, pr8790757, pr2274873539, trivial⟩ (by decide +kernel)⟩
theorem pr107603 : Nat.Prime 107603 := 
  lucas 2 [2, 11, 67, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr67, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr301503607 : Nat.Prime 301503607 := 
  lucas 3 [2, 3, 467, 107603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr467, pr107603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16281194779 : Nat.Prime 16281194779 := 
  lucas 10 [2, 3, 3, 3, 301503607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr301503607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32369 : Nat.Prime 32369 := 
  lucas 6 [2, 2, 2, 2, 7, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr20026227764455139 : Nat.Prime 20026227764455139 := 
  lucas 2 [2, 19, 32369, 16281194779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr32369, pr16281194779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item420550783053557927 : Extra.Classified 420550783053557927 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 20026227764455139] ⟨pr3, pr7, pr20026227764455139, trivial⟩ (by decide +kernel)⟩
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr10597 : Nat.Prime 10597 := 
  lucas 5 [2, 2, 3, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr487463 : Nat.Prime 487463 := 
  lucas 5 [2, 23, 10597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr10597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3539 : Nat.Prime 3539 := by norm_num
theorem pr261887 : Nat.Prime 261887 := 
  lucas 5 [2, 37, 3539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr3539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6118727869 : Nat.Prime 6118727869 := 
  lucas 2 [2, 2, 3, 3, 11, 59, 261887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr59, pr261887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item420554135492095439 : Extra.Classified 420554135492095439 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 47, 487463, 6118727869] ⟨pr3, pr47, pr487463, pr6118727869, trivial⟩ (by decide +kernel)⟩
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr925789 : Nat.Prime 925789 := 
  lucas 2 [2, 2, 3, 179, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr179, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44437873 : Nat.Prime 44437873 := 
  lucas 5 [2, 2, 2, 2, 3, 925789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr925789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1637091241321 : Nat.Prime 1637091241321 := 
  lucas 11 [2, 2, 2, 3, 5, 307, 44437873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr307, pr44437873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193176766475879 : Nat.Prime 193176766475879 := 
  lucas 7 [2, 59, 1637091241321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr1637091241321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item420932174150940349 : Extra.Classified 420932174150940349 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [2179, 193176766475879] ⟨pr2179, pr193176766475879, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr21612691 : Nat.Prime 21612691 := 
  lucas 3 [2, 3, 3, 3, 5, 11, 19, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr11, pr19, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9587 : Nat.Prime 9587 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr6503974193 : Nat.Prime 6503974193 := 
  lucas 3 [2, 2, 2, 2, 109, 389, 9587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr109, pr389, pr9587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item421705153515850121 : Extra.Classified 421705153515850121 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 21612691, 6503974193] ⟨pr3, pr21612691, pr6503974193, trivial⟩ (by decide +kernel)⟩
theorem pr8101 : Nat.Prime 8101 := by norm_num
theorem pr486061 : Nat.Prime 486061 := 
  lucas 10 [2, 2, 3, 5, 8101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr8101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3881 : Nat.Prime 3881 := by norm_num
theorem pr263909 : Nat.Prime 263909 := 
  lucas 2 [2, 2, 17, 3881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr3881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3181159087 : Nat.Prime 3181159087 := 
  lucas 3 [2, 3, 7, 7, 41, 263909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr41, pr263909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item422122801187262323 : Extra.Classified 422122801187262323 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 13, 486061, 3181159087] ⟨pr3, pr7, pr13, pr486061, pr3181159087, trivial⟩ (by decide +kernel)⟩
theorem pr4457 : Nat.Prime 4457 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr8389 : Nat.Prime 8389 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr550441 : Nat.Prime 550441 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 11, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7914651326987 : Nat.Prime 7914651326987 := 
  lucas 2 [2, 857, 8389, 550441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr857, pr8389, pr550441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141102403857524237 : Nat.Prime 141102403857524237 := 
  lucas 2 [2, 2, 4457, 7914651326987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4457, pr7914651326987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item423307211572572727 : Extra.Classified 423307211572572727 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 141102403857524237] ⟨pr3, pr141102403857524237, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr147331 : Nat.Prime 147331 := 
  lucas 10 [2, 3, 3, 5, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8009 : Nat.Prime 8009 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr26464456401013 : Nat.Prime 26464456401013 := 
  lucas 6 [2, 2, 3, 3, 7, 89, 8009, 147331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr89, pr8009, pr147331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1905440860872937 : Nat.Prime 1905440860872937 := 
  lucas 5 [2, 2, 2, 3, 3, 26464456401013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr26464456401013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item424913311974665207 : Extra.Classified 424913311974665207 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [223, 1905440860872937] ⟨pr223, pr1905440860872937, trivial⟩ (by decide +kernel)⟩
theorem pr7207 : Nat.Prime 7207 := by norm_num
theorem pr7459 : Nat.Prime 7459 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr49142399 : Nat.Prime 49142399 := 
  lucas 11 [2, 19, 23, 59, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr23, pr59, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item425321521684980491 : Extra.Classified 425321521684980491 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 23, 7207, 7459, 49142399] ⟨pr7, pr23, pr7207, pr7459, pr49142399, trivial⟩ (by decide +kernel)⟩
theorem pr233641 : Nat.Prime 233641 := 
  lucas 17 [2, 2, 2, 3, 3, 5, 11, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5839 : Nat.Prime 5839 := by norm_num
theorem pr23357 : Nat.Prime 23357 := 
  lucas 2 [2, 2, 5839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11912071 : Nat.Prime 11912071 := 
  lucas 6 [2, 3, 5, 17, 23357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr23357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr119120711 : Nat.Prime 119120711 := 
  lucas 13 [2, 5, 11912071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11912071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65039908207 : Nat.Prime 65039908207 := 
  lucas 5 [2, 3, 7, 13, 119120711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr119120711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60783956773566749 : Nat.Prime 60783956773566749 := 
  lucas 2 [2, 2, 233641, 65039908207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr233641, pr65039908207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item425487697414967371 : Extra.Classified 425487697414967371 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 60783956773566749] ⟨pr7, pr60783956773566749, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr265021 : Nat.Prime 265021 := 
  lucas 2 [2, 2, 3, 5, 7, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33392647 : Nat.Prime 33392647 := 
  lucas 3 [2, 3, 3, 7, 265021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr265021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5087 : Nat.Prime 5087 := by norm_num
theorem pr223829 : Nat.Prime 223829 := 
  lucas 2 [2, 2, 11, 5087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr5087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78340151 : Nat.Prime 78340151 := 
  lucas 7 [2, 5, 5, 7, 223829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr223829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item426405556347968803 : Extra.Classified 426405556347968803 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [163, 33392647, 78340151] ⟨pr163, pr33392647, pr78340151, trivial⟩ (by decide +kernel)⟩
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr2129 : Nat.Prime 2129 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr3012769 : Nat.Prime 3012769 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 3, 3, 11, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr11, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12051077 : Nat.Prime 12051077 := 
  lucas 2 [2, 2, 3012769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3012769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5952364360457 : Nat.Prime 5952364360457 := 
  lucas 3 [2, 2, 2, 29, 2129, 12051077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr2129, pr12051077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item426873810110173771 : Extra.Classified 426873810110173771 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5, 7, 683, 5952364360457] ⟨pr3, pr5, pr7, pr683, pr5952364360457, trivial⟩ (by decide +kernel)⟩
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr16910807 : Nat.Prime 16910807 := 
  lucas 5 [2, 11, 211, 3643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr211, pr3643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr93925291 : Nat.Prime 93925291 := 
  lucas 10 [2, 3, 5, 67, 83, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr67, pr83, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item427266814031836409 : Extra.Classified 427266814031836409 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [269, 16910807, 93925291] ⟨pr269, pr16910807, pr93925291, trivial⟩ (by decide +kernel)⟩
theorem pr114203 : Nat.Prime 114203 := 
  lucas 2 [2, 11, 29, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15074797 : Nat.Prime 15074797 := 
  lucas 2 [2, 2, 3, 11, 114203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr114203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr34981 : Nat.Prime 34981 := 
  lucas 2 [2, 2, 3, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr674993377 : Nat.Prime 674993377 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 67, 34981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr67, pr34981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4049960263 : Nat.Prime 4049960263 := 
  lucas 3 [2, 3, 674993377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr674993377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item427366301759541533 : Extra.Classified 427366301759541533 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 15074797, 4049960263] ⟨pr7, pr15074797, pr4049960263, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [414889959844823899, 415326032688368873, 415718618339083333, 416725353939161227, 417999093243334087, 418954380622686157, 419133388412931581, 419180887041856283, 419470744484984249, 419806336527333659, 419955070228660507, 420550783053557927, 420554135492095439, 420932174150940349, 421705153515850121, 422122801187262323, 423307211572572727, 424913311974665207, 425321521684980491, 425487697414967371, 426405556347968803, 426873810110173771, 427266814031836409, 427366301759541533]
theorem checked : Safe Extra.Classified entries :=
  cons item414889959844823899 (
  cons item415326032688368873 (
  cons item415718618339083333 (
  cons item416725353939161227 (
  cons item417999093243334087 (
  cons item418954380622686157 (
  cons item419133388412931581 (
  cons item419180887041856283 (
  cons item419470744484984249 (
  cons item419806336527333659 (
  cons item419955070228660507 (
  cons item420550783053557927 (
  cons item420554135492095439 (
  cons item420932174150940349 (
  cons item421705153515850121 (
  cons item422122801187262323 (
  cons item423307211572572727 (
  cons item424913311974665207 (
  cons item425321521684980491 (
  cons item425487697414967371 (
  cons item426405556347968803 (
  cons item426873810110173771 (
  cons item427266814031836409 (
  cons item427366301759541533 (nil))))))))))))))))))))))))
end Sieve.Check15b14
