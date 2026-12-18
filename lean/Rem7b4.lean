import Basic
namespace Sieve.Rem7b4
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item12941993402214451 : PrimeCert.Good 11 12941993402214451 :=
  composite 29 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5483 : Nat.Prime 5483 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr1010993 : Nat.Prime 1010993 := 
  lucas 3 [2, 2, 2, 2, 179, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr179, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr108825567320209 : Nat.Prime 108825567320209 := 
  lucas 7 [2, 2, 2, 2, 3, 409, 5483, 1010993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr409, pr5483, pr1010993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item12950242511104879 : PrimeCert.Good 11 12950242511104879 :=
  fun _ => ⟨3, by decide, by decide, success [7, 17, 108825567320209] ⟨pr7, pr17, pr108825567320209, trivial⟩ (by decide +kernel)⟩
theorem item12971742393801283 : PrimeCert.Good 11 12971742393801283 :=
  composite 19937 (by decide +kernel)
theorem item12999698068228783 : PrimeCert.Good 11 12999698068228783 :=
  composite 131 (by decide +kernel)
theorem item13033505281388551 : PrimeCert.Good 11 13033505281388551 :=
  composite 233 (by decide +kernel)
theorem item13038202397358331 : PrimeCert.Good 11 13038202397358331 :=
  composite 3067 (by decide +kernel)
theorem item13038607573634707 : PrimeCert.Good 11 13038607573634707 :=
  composite 31 (by decide +kernel)
theorem item13048229282873551 : PrimeCert.Good 11 13048229282873551 :=
  composite 13 (by decide +kernel)
theorem item13069980210396787 : PrimeCert.Good 11 13069980210396787 :=
  composite 29 (by decide +kernel)
theorem item13106973049870723 : PrimeCert.Good 11 13106973049870723 :=
  composite 89 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr146011 : Nat.Prime 146011 := 
  lucas 2 [2, 3, 5, 31, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2336177 : Nat.Prime 2336177 := 
  lucas 3 [2, 2, 2, 2, 146011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr146011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr54251 : Nat.Prime 54251 := 
  lucas 2 [2, 5, 5, 5, 7, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49259909 : Nat.Prime 49259909 := 
  lucas 2 [2, 2, 227, 54251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr227, pr54251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5615629627 : Nat.Prime 5615629627 := 
  lucas 3 [2, 3, 19, 49259909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr49259909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13119104775115987 : PrimeCert.Good 11 13119104775115987 :=
  fun _ => ⟨3, by decide, by decide, success [2336177, 5615629627] ⟨pr2336177, pr5615629627, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr40771 : Nat.Prime 40771 := 
  lucas 10 [2, 3, 3, 3, 5, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr5896628189 : Nat.Prime 5896628189 := 
  lucas 2 [2, 2, 11, 19, 173, 40771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19, pr173, pr40771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13136478796313287 : PrimeCert.Good 11 13136478796313287 :=
  fun _ => ⟨5, by decide, by decide, success [5, 113, 3943, 5896628189] ⟨pr5, pr113, pr3943, pr5896628189, trivial⟩ (by decide +kernel)⟩
theorem item13233448271466187 : PrimeCert.Good 11 13233448271466187 :=
  composite 163 (by decide +kernel)
theorem item13248723696796303 : PrimeCert.Good 11 13248723696796303 :=
  composite 139241 (by decide +kernel)
theorem item13263050122334107 : PrimeCert.Good 11 13263050122334107 :=
  composite 193 (by decide +kernel)
theorem item13297658598417967 : PrimeCert.Good 11 13297658598417967 :=
  composite 7211 (by decide +kernel)
theorem item13431958995061303 : PrimeCert.Good 11 13431958995061303 :=
  composite 47 (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr160751 : Nat.Prime 160751 := 
  lucas 13 [2, 5, 5, 5, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr404449517 : Nat.Prime 404449517 := 
  lucas 2 [2, 2, 17, 37, 160751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr37, pr160751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13507720438816951 : PrimeCert.Good 11 13507720438816951 :=
  fun _ => ⟨2, by decide, by decide, success [3, 7, 37, 53, 811, 404449517] ⟨pr3, pr7, pr37, pr53, pr811, pr404449517, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr145679 : Nat.Prime 145679 := 
  lucas 7 [2, 13, 13, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr4421707201 : Nat.Prime 4421707201 := 
  lucas 22 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 37, 43, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr37, pr43, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item13527147550024123 : PrimeCert.Good 11 13527147550024123 :=
  fun _ => ⟨6, by decide, by decide, success [3, 7, 145679, 4421707201] ⟨pr3, pr7, pr145679, pr4421707201, trivial⟩ (by decide +kernel)⟩
theorem item13556518946338327 : PrimeCert.Good 11 13556518946338327 :=
  composite 701 (by decide +kernel)
theorem item13575030716756527 : PrimeCert.Good 11 13575030716756527 :=
  composite 29 (by decide +kernel)
theorem item13777401407562223 : PrimeCert.Good 11 13777401407562223 :=
  composite 148691 (by decide +kernel)
theorem item13851981214033687 : PrimeCert.Good 11 13851981214033687 :=
  composite 1499 (by decide +kernel)
theorem item13852858165754983 : PrimeCert.Good 11 13852858165754983 :=
  composite 59 (by decide +kernel)
theorem item13879979137916179 : PrimeCert.Good 11 13879979137916179 :=
  composite 151 (by decide +kernel)
theorem item13895764809442639 : PrimeCert.Good 11 13895764809442639 :=
  composite 13649 (by decide +kernel)
theorem item13933639218792427 : PrimeCert.Good 11 13933639218792427 :=
  composite 349 (by decide +kernel)
theorem item14044781878159579 : PrimeCert.Good 11 14044781878159579 :=
  composite 59 (by decide +kernel)
theorem item14074823239457803 : PrimeCert.Good 11 14074823239457803 :=
  composite 29310893 (by decide +kernel)
theorem item14278290755469451 : PrimeCert.Good 11 14278290755469451 :=
  composite 37 (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr39239 : Nat.Prime 39239 := 
  lucas 7 [2, 23, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr52901153 : Nat.Prime 52901153 := 
  lucas 5 [2, 2, 2, 2, 2, 41, 61, 661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr41, pr61, pr661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3279871487 : Nat.Prime 3279871487 := 
  lucas 5 [2, 31, 52901153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr52901153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14285575377901627 : PrimeCert.Good 11 14285575377901627 :=
  fun _ => ⟨2, by decide, by decide, success [3, 37, 39239, 3279871487] ⟨pr3, pr37, pr39239, pr3279871487, trivial⟩ (by decide +kernel)⟩
theorem item14405300612240731 : PrimeCert.Good 11 14405300612240731 :=
  composite 56081 (by decide +kernel)
theorem item14470480229529283 : PrimeCert.Good 11 14470480229529283 :=
  composite 1763303 (by decide +kernel)
theorem item14472395132356231 : PrimeCert.Good 11 14472395132356231 :=
  composite 7 (by decide +kernel)
theorem item14497114772484907 : PrimeCert.Good 11 14497114772484907 :=
  composite 67 (by decide +kernel)
theorem item14520735508246927 : PrimeCert.Good 11 14520735508246927 :=
  composite 1303 (by decide +kernel)
theorem item14618698350566983 : PrimeCert.Good 11 14618698350566983 :=
  composite 3571 (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr5779 : Nat.Prime 5779 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr33889 : Nat.Prime 33889 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24738971 : Nat.Prime 24738971 := 
  lucas 2 [2, 5, 73, 33889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr33889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14628190685495983 : PrimeCert.Good 11 14628190685495983 :=
  fun _ => ⟨9, by decide, by decide, success [7, 47, 311, 5779, 24738971] ⟨pr7, pr47, pr311, pr5779, pr24738971, trivial⟩ (by decide +kernel)⟩
theorem item14651606658252103 : PrimeCert.Good 11 14651606658252103 :=
  composite 1607 (by decide +kernel)
theorem item14662372211422027 : PrimeCert.Good 11 14662372211422027 :=
  composite 67 (by decide +kernel)
theorem item14667791746233931 : PrimeCert.Good 11 14667791746233931 :=
  composite 15641 (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1973 : Nat.Prime 1973 := by norm_num
theorem pr1767809 : Nat.Prime 1767809 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 7, 1973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr1973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr465761 : Nat.Prime 465761 := 
  lucas 11 [2, 2, 2, 2, 2, 5, 41, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr41, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13972831 : Nat.Prime 13972831 := 
  lucas 3 [2, 3, 5, 465761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr465761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14746673949175627 : PrimeCert.Good 11 14746673949175627 :=
  fun _ => ⟨6, by decide, by decide, success [3, 199, 1767809, 13972831] ⟨pr3, pr199, pr1767809, pr13972831, trivial⟩ (by decide +kernel)⟩
theorem item14750171760156127 : PrimeCert.Good 11 14750171760156127 :=
  composite 43 (by decide +kernel)
theorem pr967 : Nat.Prime 967 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1091119 : Nat.Prime 1091119 := 
  lucas 6 [2, 3, 7, 83, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr83, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272762292097 : Nat.Prime 272762292097 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 31, 1091119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr31, pr1091119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1091049168389 : Nat.Prime 1091049168389 := 
  lucas 2 [2, 2, 272762292097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr272762292097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2182098336779 : Nat.Prime 2182098336779 := 
  lucas 2 [2, 1091049168389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1091049168389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14770623641657083 : PrimeCert.Good 11 14770623641657083 :=
  fun _ => ⟨5, by decide, by decide, success [7, 967, 2182098336779] ⟨pr7, pr967, pr2182098336779, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr19208821 : Nat.Prime 19208821 := 
  lucas 6 [2, 2, 3, 5, 389, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr389, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr678263469511 : Nat.Prime 678263469511 := 
  lucas 6 [2, 3, 5, 11, 107, 19208821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr107, pr19208821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2954515673189917 : Nat.Prime 2954515673189917 := 
  lucas 5 [2, 2, 3, 3, 11, 11, 678263469511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr11, pr678263469511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14772578365949587 : PrimeCert.Good 11 14772578365949587 :=
  fun _ => ⟨1, by decide, by decide, success [5, 2954515673189917] ⟨pr5, pr2954515673189917, trivial⟩ (by decide +kernel)⟩
theorem item14773252450992631 : PrimeCert.Good 11 14773252450992631 :=
  composite 19783261 (by decide +kernel)
theorem item14778556527739687 : PrimeCert.Good 11 14778556527739687 :=
  composite 43487 (by decide +kernel)
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr20981 : Nat.Prime 20981 := 
  lucas 2 [2, 2, 5, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr125887 : Nat.Prime 125887 := 
  lucas 3 [2, 3, 20981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5563 : Nat.Prime 5563 := by norm_num
theorem pr386917777 : Nat.Prime 386917777 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 3, 7, 23, 5563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr23, pr5563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14855915048925823 : PrimeCert.Good 11 14855915048925823 :=
  fun _ => ⟨7, by decide, by decide, success [5, 61, 125887, 386917777] ⟨pr5, pr61, pr125887, pr386917777, trivial⟩ (by decide +kernel)⟩
theorem item14859055478783779 : PrimeCert.Good 11 14859055478783779 :=
  composite 53 (by decide +kernel)
theorem item14863049870155495 : PrimeCert.Good 11 14863049870155495 :=
  composite 5 (by decide +kernel)
theorem pr621721 : Nat.Prime 621721 := 
  lucas 17 [2, 2, 2, 3, 3, 5, 11, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr3563657 : Nat.Prime 3563657 := 
  lucas 3 [2, 2, 2, 307, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr307, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr705604087 : Nat.Prime 705604087 := 
  lucas 3 [2, 3, 3, 11, 3563657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr3563657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14915421871506719 : Nat.Prime 14915421871506719 := 
  lucas 23 [2, 17, 621721, 705604087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr621721, pr705604087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item14915421871506727 : PrimeCert.Good 11 14915421871506727 :=
  fun _ => ⟨3, by decide, by decide, success [14915421871506719] ⟨pr14915421871506719, trivial⟩ (by decide +kernel)⟩
theorem item15006671866780351 : PrimeCert.Good 11 15006671866780351 :=
  composite 3354521 (by decide +kernel)
theorem item15058842829270423 : PrimeCert.Good 11 15058842829270423 :=
  composite 23 (by decide +kernel)
theorem item15091108127907379 : PrimeCert.Good 11 15091108127907379 :=
  composite 23 (by decide +kernel)
theorem item15097877984333239 : PrimeCert.Good 11 15097877984333239 :=
  composite 62827 (by decide +kernel)
theorem item15176052243683251 : PrimeCert.Good 11 15176052243683251 :=
  composite 277 (by decide +kernel)
theorem item15193429846497151 : PrimeCert.Good 11 15193429846497151 :=
  composite 4376851 (by decide +kernel)
theorem item15193791937895803 : PrimeCert.Good 11 15193791937895803 :=
  composite 1501873 (by decide +kernel)
theorem item15195209318532079 : PrimeCert.Good 11 15195209318532079 :=
  composite 3547 (by decide +kernel)
theorem item15208240502460427 : PrimeCert.Good 11 15208240502460427 :=
  composite 179 (by decide +kernel)
theorem item15211483232078239 : PrimeCert.Good 11 15211483232078239 :=
  composite 37 (by decide +kernel)
theorem item15362412664913323 : PrimeCert.Good 11 15362412664913323 :=
  composite 59 (by decide +kernel)
theorem item15498748532317003 : PrimeCert.Good 11 15498748532317003 :=
  composite 97 (by decide +kernel)
theorem item15512957376187039 : PrimeCert.Good 11 15512957376187039 :=
  composite 227 (by decide +kernel)
theorem item15630330177589327 : PrimeCert.Good 11 15630330177589327 :=
  composite 16033 (by decide +kernel)
theorem item15670357241406487 : PrimeCert.Good 11 15670357241406487 :=
  composite 9619 (by decide +kernel)
theorem item15729538122941623 : PrimeCert.Good 11 15729538122941623 :=
  composite 5807 (by decide +kernel)
theorem item15758179213098103 : PrimeCert.Good 11 15758179213098103 :=
  composite 4409 (by decide +kernel)
theorem item15763366253487427 : PrimeCert.Good 11 15763366253487427 :=
  composite 157 (by decide +kernel)
theorem item15829744055155531 : PrimeCert.Good 11 15829744055155531 :=
  composite 73063 (by decide +kernel)
theorem item15845634745370179 : PrimeCert.Good 11 15845634745370179 :=
  composite 4657 (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr64215841 : Nat.Prime 64215841 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 5, 13, 41, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr41, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4880403917 : Nat.Prime 4880403917 := 
  lucas 2 [2, 2, 19, 64215841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr64215841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11303015471773 : Nat.Prime 11303015471773 := 
  lucas 2 [2, 2, 3, 193, 4880403917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr193, pr4880403917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item15858130706897551 : PrimeCert.Good 11 15858130706897551 :=
  fun _ => ⟨5, by decide, by decide, success [23, 61, 11303015471773] ⟨pr23, pr61, pr11303015471773, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [12941993402214451, 12950242511104879, 12971742393801283, 12999698068228783, 13033505281388551, 13038202397358331, 13038607573634707, 13048229282873551, 13069980210396787, 13106973049870723, 13119104775115987, 13136478796313287, 13233448271466187, 13248723696796303, 13263050122334107, 13297658598417967, 13431958995061303, 13507720438816951, 13527147550024123, 13556518946338327, 13575030716756527, 13777401407562223, 13851981214033687, 13852858165754983, 13879979137916179, 13895764809442639, 13933639218792427, 14044781878159579, 14074823239457803, 14278290755469451, 14285575377901627, 14405300612240731, 14470480229529283, 14472395132356231, 14497114772484907, 14520735508246927, 14618698350566983, 14628190685495983, 14651606658252103, 14662372211422027, 14667791746233931, 14746673949175627, 14750171760156127, 14770623641657083, 14772578365949587, 14773252450992631, 14778556527739687, 14855915048925823, 14859055478783779, 14863049870155495, 14915421871506727, 15006671866780351, 15058842829270423, 15091108127907379, 15097877984333239, 15176052243683251, 15193429846497151, 15193791937895803, 15195209318532079, 15208240502460427, 15211483232078239, 15362412664913323, 15498748532317003, 15512957376187039, 15630330177589327, 15670357241406487, 15729538122941623, 15758179213098103, 15763366253487427, 15829744055155531, 15845634745370179, 15858130706897551]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item12941993402214451 (
  cons item12950242511104879 (
  cons item12971742393801283 (
  cons item12999698068228783 (
  cons item13033505281388551 (
  cons item13038202397358331 (
  cons item13038607573634707 (
  cons item13048229282873551 (
  cons item13069980210396787 (
  cons item13106973049870723 (
  cons item13119104775115987 (
  cons item13136478796313287 (
  cons item13233448271466187 (
  cons item13248723696796303 (
  cons item13263050122334107 (
  cons item13297658598417967 (
  cons item13431958995061303 (
  cons item13507720438816951 (
  cons item13527147550024123 (
  cons item13556518946338327 (
  cons item13575030716756527 (
  cons item13777401407562223 (
  cons item13851981214033687 (
  cons item13852858165754983 (
  cons item13879979137916179 (
  cons item13895764809442639 (
  cons item13933639218792427 (
  cons item14044781878159579 (
  cons item14074823239457803 (
  cons item14278290755469451 (
  cons item14285575377901627 (
  cons item14405300612240731 (
  cons item14470480229529283 (
  cons item14472395132356231 (
  cons item14497114772484907 (
  cons item14520735508246927 (
  cons item14618698350566983 (
  cons item14628190685495983 (
  cons item14651606658252103 (
  cons item14662372211422027 (
  cons item14667791746233931 (
  cons item14746673949175627 (
  cons item14750171760156127 (
  cons item14770623641657083 (
  cons item14772578365949587 (
  cons item14773252450992631 (
  cons item14778556527739687 (
  cons item14855915048925823 (
  cons item14859055478783779 (
  cons item14863049870155495 (
  cons item14915421871506727 (
  cons item15006671866780351 (
  cons item15058842829270423 (
  cons item15091108127907379 (
  cons item15097877984333239 (
  cons item15176052243683251 (
  cons item15193429846497151 (
  cons item15193791937895803 (
  cons item15195209318532079 (
  cons item15208240502460427 (
  cons item15211483232078239 (
  cons item15362412664913323 (
  cons item15498748532317003 (
  cons item15512957376187039 (
  cons item15630330177589327 (
  cons item15670357241406487 (
  cons item15729538122941623 (
  cons item15758179213098103 (
  cons item15763366253487427 (
  cons item15829744055155531 (
  cons item15845634745370179 (
  cons item15858130706897551 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b4
