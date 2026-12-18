import Extra
namespace Sieve.Check15b41
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr8627 : Nat.Prime 8627 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr10331 : Nat.Prime 10331 := 
  lucas 2 [2, 5, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20663 : Nat.Prime 20663 := 
  lucas 5 [2, 10331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr821761021819 : Nat.Prime 821761021819 := 
  lucas 3 [2, 3, 3, 11, 353, 569, 20663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr353, pr569, pr20663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14178664670465027 : Nat.Prime 14178664670465027 := 
  lucas 2 [2, 8627, 821761021819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr8627, pr821761021819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item836541215557436657 : Extra.Classified 836541215557436657 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [59, 14178664670465027] ⟨pr59, pr14178664670465027, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr4241 : Nat.Prime 4241 := by norm_num
theorem pr25447 : Nat.Prime 25447 := 
  lucas 3 [2, 3, 4241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101789 : Nat.Prime 101789 := 
  lucas 2 [2, 2, 25447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr25447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr9643961 : Nat.Prime 9643961 := 
  lucas 6 [2, 2, 2, 5, 353, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr353, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19287923 : Nat.Prime 19287923 := 
  lucas 2 [2, 9643961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9643961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10916964419 : Nat.Prime 10916964419 := 
  lucas 2 [2, 283, 19287923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr283, pr19287923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item836753849107932071 : Extra.Classified 836753849107932071 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 251, 101789, 10916964419] ⟨pr3, pr251, pr101789, pr10916964419, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr5209 : Nat.Prime 5209 := by norm_num
theorem pr750097 : Nat.Prime 750097 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr19402183 : Nat.Prime 19402183 := 
  lucas 5 [2, 3, 3, 617, 1747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr617, pr1747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr77608733 : Nat.Prime 77608733 := 
  lucas 2 [2, 2, 19402183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19402183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item838573790667256289 : Extra.Classified 838573790667256289 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 43, 67, 750097, 77608733] ⟨pr5, pr43, pr67, pr750097, pr77608733, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr1532929 : Nat.Prime 1532929 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr1093 : Nat.Prime 1093 := by norm_num
theorem pr6582047 : Nat.Prime 6582047 := 
  lucas 5 [2, 1093, 3011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1093, pr3011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92148659 : Nat.Prime 92148659 := 
  lucas 2 [2, 7, 6582047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr6582047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item839492441106809989 : Extra.Classified 839492441106809989 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 283, 1532929, 92148659] ⟨pr3, pr7, pr283, pr1532929, pr92148659, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr111637 : Nat.Prime 111637 := 
  lucas 5 [2, 2, 3, 3, 7, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3529 : Nat.Prime 3529 := by norm_num
theorem pr310553 : Nat.Prime 310553 := 
  lucas 3 [2, 2, 2, 11, 3529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr3529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91302583 : Nat.Prime 91302583 := 
  lucas 5 [2, 3, 7, 7, 310553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr310553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9886964064619871 : Nat.Prime 9886964064619871 := 
  lucas 11 [2, 5, 97, 111637, 91302583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr97, pr111637, pr91302583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item840391945492691083 : Extra.Classified 840391945492691083 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 17, 9886964064619871] ⟨pr5, pr17, pr9886964064619871, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr43691 : Nat.Prime 43691 := 
  lucas 6 [2, 5, 17, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr42486877 : Nat.Prime 42486877 := 
  lucas 2 [2, 2, 3, 3, 3, 17, 73, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr17, pr73, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120079955522836817 : Nat.Prime 120079955522836817 := 
  lucas 3 [2, 2, 2, 2, 13, 311, 43691, 42486877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr311, pr43691, pr42486877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item840559688659857721 : Extra.Classified 840559688659857721 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 120079955522836817] ⟨pr7, pr120079955522836817, trivial⟩ (by decide +kernel)⟩
theorem pr9967 : Nat.Prime 9967 := by norm_num
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr1042577 : Nat.Prime 1042577 := 
  lucas 3 [2, 2, 2, 2, 17, 3833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr17, pr3833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1721 : Nat.Prime 1721 := by norm_num
theorem pr96377 : Nat.Prime 96377 := 
  lucas 3 [2, 2, 2, 7, 1721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr1721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40059543226141721 : Nat.Prime 40059543226141721 := 
  lucas 3 [2, 2, 2, 5, 9967, 96377, 1042577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr9967, pr96377, pr1042577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item841250407748978189 : Extra.Classified 841250407748978189 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 40059543226141721] ⟨pr3, pr7, pr40059543226141721, trivial⟩ (by decide +kernel)⟩
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr1916391430896251 : Nat.Prime 1916391430896251 := 
  lucas 2 [2, 5, 5, 5, 5, 7, 11, 47, 107, 1361, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr7, pr11, pr47, pr107, pr1361, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item841295838163454221 : Extra.Classified 841295838163454221 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [439, 1916391430896251] ⟨pr439, pr1916391430896251, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr52289 : Nat.Prime 52289 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 19, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr7789217 : Nat.Prime 7789217 := 
  lucas 3 [2, 2, 2, 2, 2, 47, 5179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr47, pr5179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr436196153 : Nat.Prime 436196153 := 
  lucas 3 [2, 2, 2, 7, 7789217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr7789217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1368495638653021 : Nat.Prime 1368495638653021 := 
  lucas 2 [2, 2, 3, 5, 52289, 436196153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr52289, pr436196153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item841624817771607923 : Extra.Classified 841624817771607923 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 41, 1368495638653021] ⟨pr3, pr5, pr41, pr1368495638653021, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr4759 : Nat.Prime 4759 := by norm_num
theorem pr346501 : Nat.Prime 346501 := 
  lucas 17 [2, 2, 3, 3, 5, 5, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr204019 : Nat.Prime 204019 := 
  lucas 2 [2, 3, 37, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3672343 : Nat.Prime 3672343 := 
  lucas 5 [2, 3, 3, 204019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr204019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item841740522669670439 : Extra.Classified 841740522669670439 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [139, 4759, 346501, 3672343] ⟨pr139, pr4759, pr346501, pr3672343, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr4639 : Nat.Prime 4639 := by norm_num
theorem pr5881 : Nat.Prime 5881 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr11497 : Nat.Prime 11497 := 
  lucas 7 [2, 2, 2, 3, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr19291967 : Nat.Prime 19291967 := 
  lucas 5 [2, 839, 11497] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr839, pr11497, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item842642567010092249 : Extra.Classified 842642567010092249 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1601, 4639, 5881, 19291967] ⟨pr1601, pr4639, pr5881, pr19291967, trivial⟩ (by decide +kernel)⟩
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr698557 : Nat.Prime 698557 := 
  lucas 2 [2, 2, 3, 23, 2531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr2531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6571 : Nat.Prime 6571 := by norm_num
theorem pr105137 : Nat.Prime 105137 := 
  lucas 3 [2, 2, 2, 2, 6571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr6571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr591921311 : Nat.Prime 591921311 := 
  lucas 11 [2, 5, 563, 105137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr563, pr105137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item843107690731138949 : Extra.Classified 843107690731138949 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [2039, 698557, 591921311] ⟨pr2039, pr698557, pr591921311, trivial⟩ (by decide +kernel)⟩
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr79399 : Nat.Prime 79399 := 
  lucas 3 [2, 3, 3, 11, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16197397 : Nat.Prime 16197397 := 
  lucas 2 [2, 2, 3, 17, 79399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr79399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50642219 : Nat.Prime 50642219 := 
  lucas 2 [2, 11, 17, 43, 47, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr43, pr47, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101284439 : Nat.Prime 101284439 := 
  lucas 7 [2, 50642219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr50642219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr202568879 : Nat.Prime 202568879 := 
  lucas 7 [2, 101284439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101284439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item843239758123046495 : Extra.Classified 843239758123046495 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [257, 16197397, 202568879] ⟨pr257, pr16197397, pr202568879, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr46273 : Nat.Prime 46273 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr24749 : Nat.Prime 24749 := 
  lucas 2 [2, 2, 23, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50118506929 : Nat.Prime 50118506929 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 7, 7, 7, 41, 24749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr7, pr41, pr24749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200474027717 : Nat.Prime 200474027717 := 
  lucas 2 [2, 2, 50118506929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr50118506929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item844164656293935433 : Extra.Classified 844164656293935433 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 13, 46273, 200474027717] ⟨pr7, pr13, pr46273, pr200474027717, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr9281 : Nat.Prime 9281 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr1499 : Nat.Prime 1499 := by norm_num
theorem pr2557 : Nat.Prime 2557 := by norm_num
theorem pr9091740797 : Nat.Prime 9091740797 := 
  lucas 2 [2, 2, 593, 1499, 2557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr593, pr1499, pr2557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item844732648279276591 : Extra.Classified 844732648279276591 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 47, 71, 9281, 9091740797] ⟨pr3, pr47, pr71, pr9281, pr9091740797, trivial⟩ (by decide +kernel)⟩
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr35141 : Nat.Prime 35141 := 
  lucas 2 [2, 2, 5, 7, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20452063 : Nat.Prime 20452063 := 
  lucas 5 [2, 3, 97, 35141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr97, pr35141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item844773879154376767 : Extra.Classified 844773879154376767 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 593, 991, 3347, 20452063] ⟨pr3, pr7, pr593, pr991, pr3347, pr20452063, trivial⟩ (by decide +kernel)⟩
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr5261 : Nat.Prime 5261 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr9283 : Nat.Prime 9283 := by norm_num
theorem pr92831 : Nat.Prime 92831 := 
  lucas 7 [2, 5, 9283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr9283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32317998679 : Nat.Prime 32317998679 := 
  lucas 6 [2, 3, 3, 3, 3, 7, 307, 92831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr307, pr92831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item845194230510638681 : Extra.Classified 845194230510638681 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1657, 5261, 32317998679] ⟨pr3, pr1657, pr5261, pr32317998679, trivial⟩ (by decide +kernel)⟩
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr5501 : Nat.Prime 5501 := by norm_num
theorem pr277261403 : Nat.Prime 277261403 := 
  lucas 2 [2, 11, 29, 79, 5501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr79, pr5501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr554522807 : Nat.Prime 554522807 := 
  lucas 5 [2, 277261403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr277261403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr1060985122317311 : Nat.Prime 1060985122317311 := 
  lucas 11 [2, 5, 73, 2621, 554522807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr2621, pr554522807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item845605142486897123 : Extra.Classified 845605142486897123 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [797, 1060985122317311] ⟨pr797, pr1060985122317311, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr21101 : Nat.Prime 21101 := 
  lucas 2 [2, 2, 5, 5, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8747 : Nat.Prime 8747 := by norm_num
theorem pr209929 : Nat.Prime 209929 := 
  lucas 7 [2, 2, 2, 3, 8747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr8747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr144851011 : Nat.Prime 144851011 := 
  lucas 2 [2, 3, 5, 23, 209929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr209929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2317616177 : Nat.Prime 2317616177 := 
  lucas 3 [2, 2, 2, 2, 144851011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr144851011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1909715729849 : Nat.Prime 1909715729849 := 
  lucas 3 [2, 2, 2, 103, 2317616177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr103, pr2317616177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item846235143926419241 : Extra.Classified 846235143926419241 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 21101, 1909715729849] ⟨pr3, pr7, pr21101, pr1909715729849, trivial⟩ (by decide +kernel)⟩
theorem pr9929 : Nat.Prime 9929 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr157057 : Nat.Prime 157057 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr653113 : Nat.Prime 653113 := 
  lucas 5 [2, 2, 2, 3, 3, 47, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr47, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10449809 : Nat.Prime 10449809 := 
  lucas 3 [2, 2, 2, 2, 653113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr653113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3282431304227 : Nat.Prime 3282431304227 := 
  lucas 2 [2, 157057, 10449809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157057, pr10449809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85343213909903 : Nat.Prime 85343213909903 := 
  lucas 5 [2, 13, 3282431304227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3282431304227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item847372770911426951 : Extra.Classified 847372770911426951 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [9929, 85343213909903] ⟨pr9929, pr85343213909903, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr254141 : Nat.Prime 254141 := 
  lucas 2 [2, 2, 5, 97, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr97, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2053 : Nat.Prime 2053 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr38803 : Nat.Prime 38803 := 
  lucas 5 [2, 3, 29, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr1112089323641 : Nat.Prime 1112089323641 := 
  lucas 3 [2, 2, 2, 5, 349, 2053, 38803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr349, pr2053, pr38803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item847882478398346239 : Extra.Classified 847882478398346239 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 254141, 1112089323641] ⟨pr3, pr254141, pr1112089323641, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr11587 : Nat.Prime 11587 := 
  lucas 2 [2, 3, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr6006205571621 : Nat.Prime 6006205571621 := 
  lucas 2 [2, 2, 5, 41, 43, 61, 241, 11587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr41, pr43, pr61, pr241, pr11587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item848058208096170341 : Extra.Classified 848058208096170341 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 23, 877, 6006205571621] ⟨pr7, pr23, pr877, pr6006205571621, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr241303 : Nat.Prime 241303 := 
  lucas 5 [2, 3, 131, 307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr131, pr307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr171807737 : Nat.Prime 171807737 := 
  lucas 3 [2, 2, 2, 89, 241303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr241303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28176468869 : Nat.Prime 28176468869 := 
  lucas 2 [2, 2, 41, 171807737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr171807737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr8509293598439 : Nat.Prime 8509293598439 := 
  lucas 7 [2, 151, 28176468869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr28176468869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr282695751927340459 : Nat.Prime 282695751927340459 := 
  lucas 2 [2, 3, 7, 7, 113, 8509293598439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr113, pr8509293598439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item848087255782025473 : Extra.Classified 848087255782025473 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 282695751927340459] ⟨pr3, pr282695751927340459, trivial⟩ (by decide +kernel)⟩
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr4967 : Nat.Prime 4967 := by norm_num
theorem pr29803 : Nat.Prime 29803 := 
  lucas 7 [2, 3, 4967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr298031 : Nat.Prime 298031 := 
  lucas 13 [2, 5, 29803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3885728179 : Nat.Prime 3885728179 := 
  lucas 2 [2, 3, 41, 53, 298031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr53, pr298031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr42157 : Nat.Prime 42157 := 
  lucas 2 [2, 2, 3, 3, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr982863857052619 : Nat.Prime 982863857052619 := 
  lucas 3 [2, 3, 42157, 3885728179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr42157, pr3885728179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item848211508636418389 : Extra.Classified 848211508636418389 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [863, 982863857052619] ⟨pr863, pr982863857052619, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [836541215557436657, 836753849107932071, 838573790667256289, 839492441106809989, 840391945492691083, 840559688659857721, 841250407748978189, 841295838163454221, 841624817771607923, 841740522669670439, 842642567010092249, 843107690731138949, 843239758123046495, 844164656293935433, 844732648279276591, 844773879154376767, 845194230510638681, 845605142486897123, 846235143926419241, 847372770911426951, 847882478398346239, 848058208096170341, 848087255782025473, 848211508636418389]
theorem checked : Safe Extra.Classified entries :=
  cons item836541215557436657 (
  cons item836753849107932071 (
  cons item838573790667256289 (
  cons item839492441106809989 (
  cons item840391945492691083 (
  cons item840559688659857721 (
  cons item841250407748978189 (
  cons item841295838163454221 (
  cons item841624817771607923 (
  cons item841740522669670439 (
  cons item842642567010092249 (
  cons item843107690731138949 (
  cons item843239758123046495 (
  cons item844164656293935433 (
  cons item844732648279276591 (
  cons item844773879154376767 (
  cons item845194230510638681 (
  cons item845605142486897123 (
  cons item846235143926419241 (
  cons item847372770911426951 (
  cons item847882478398346239 (
  cons item848058208096170341 (
  cons item848087255782025473 (
  cons item848211508636418389 (nil))))))))))))))))))))))))
end Sieve.Check15b41
