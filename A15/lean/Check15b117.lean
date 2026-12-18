import Extra
namespace Sieve.Check15b117
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr16196311 : Nat.Prime 16196311 := 
  lucas 3 [2, 3, 3, 5, 13, 109, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr109, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2429446651 : Nat.Prime 2429446651 := 
  lucas 3 [2, 3, 5, 5, 16196311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr16196311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr68024506229 : Nat.Prime 68024506229 := 
  lucas 2 [2, 2, 7, 2429446651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr2429446651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1924845032759446487 : Extra.Classified 1924845032759446487 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [17, 619, 2689, 68024506229] ⟨pr17, pr619, pr2689, pr68024506229, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr9923 : Nat.Prime 9923 := by norm_num
theorem pr357229 : Nat.Prime 357229 := 
  lucas 7 [2, 2, 3, 3, 9923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr9923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5531 : Nat.Prime 5531 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr490301027 : Nat.Prime 490301027 := 
  lucas 2 [2, 127, 349, 5531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr127, pr349, pr5531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1925771452588142149 : Extra.Classified 1925771452588142149 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 733, 357229, 490301027] ⟨pr3, pr5, pr733, pr357229, pr490301027, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr385663 : Nat.Prime 385663 := 
  lucas 3 [2, 3, 17, 19, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3856631 : Nat.Prime 3856631 := 
  lucas 7 [2, 5, 385663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr385663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr46365391 : Nat.Prime 46365391 := 
  lucas 3 [2, 3, 3, 5, 271, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr271, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278192347 : Nat.Prime 278192347 := 
  lucas 2 [2, 3, 46365391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr46365391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1925828986778308327 : Extra.Classified 1925828986778308327 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 359, 3856631, 278192347] ⟨pr5, pr359, pr3856631, pr278192347, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2749 : Nat.Prime 2749 := by norm_num
theorem pr142949 : Nat.Prime 142949 := 
  lucas 2 [2, 2, 13, 2749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr2749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr35999 : Nat.Prime 35999 := 
  lucas 13 [2, 41, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71999 : Nat.Prime 71999 := 
  lucas 7 [2, 35999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr35999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11128165441 : Nat.Prime 11128165441 := 
  lucas 22 [2, 2, 2, 2, 2, 2, 3, 5, 7, 23, 71999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr23, pr71999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1926410507288507783 : Extra.Classified 1926410507288507783 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 173, 142949, 11128165441] ⟨pr7, pr173, pr142949, pr11128165441, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr193357 : Nat.Prime 193357 := 
  lucas 2 [2, 2, 3, 3, 41, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr41, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr17299 : Nat.Prime 17299 := 
  lucas 2 [2, 3, 3, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1245529 : Nat.Prime 1245529 := 
  lucas 7 [2, 2, 2, 3, 3, 17299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr17299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr333433 : Nat.Prime 333433 := 
  lucas 10 [2, 2, 2, 3, 3, 11, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1333733 : Nat.Prime 1333733 := 
  lucas 2 [2, 2, 333433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr333433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8002399 : Nat.Prime 8002399 := 
  lucas 3 [2, 3, 1333733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1333733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1927231762194297371 : Extra.Classified 1927231762194297371 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [193357, 1245529, 8002399] ⟨pr193357, pr1245529, pr8002399, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr577457 : Nat.Prime 577457 := 
  lucas 3 [2, 2, 2, 2, 11, 17, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr17, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16699 : Nat.Prime 16699 := 
  lucas 3 [2, 3, 11, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr86968393 : Nat.Prime 86968393 := 
  lucas 5 [2, 2, 2, 3, 7, 31, 16699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr31, pr16699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1928216378420895523 : Extra.Classified 1928216378420895523 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 7, 1097, 577457, 86968393] ⟨pr5, pr7, pr1097, pr577457, pr86968393, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr10789 : Nat.Prime 10789 := 
  lucas 2 [2, 2, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr155443 : Nat.Prime 155443 := 
  lucas 5 [2, 3, 7, 3701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr3701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr98713 : Nat.Prime 98713 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62246445726690377 : Nat.Prime 62246445726690377 := 
  lucas 3 [2, 2, 2, 47, 10789, 98713, 155443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr47, pr10789, pr98713, pr155443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1929639817527402199 : Extra.Classified 1929639817527402199 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 62246445726690377] ⟨pr31, pr62246445726690377, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr17690293 : Nat.Prime 17690293 := 
  lucas 2 [2, 2, 3, 3, 3, 19, 37, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr19, pr37, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14718323777 : Nat.Prime 14718323777 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 17690293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr17690293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88309942663 : Nat.Prime 88309942663 := 
  lucas 3 [2, 3, 14718323777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr14718323777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1929645279509134349 : Extra.Classified 1929645279509134349 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 41, 59, 3011, 88309942663] ⟨pr3, pr41, pr59, pr3011, pr88309942663, trivial⟩ (by decide +kernel)⟩
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr224291 : Nat.Prime 224291 := 
  lucas 6 [2, 5, 11, 2039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr2039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr85903 : Nat.Prime 85903 := 
  lucas 3 [2, 3, 103, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2061673 : Nat.Prime 2061673 := 
  lucas 5 [2, 2, 2, 3, 85903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr85903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7643 : Nat.Prime 7643 := by norm_num
theorem pr4173079 : Nat.Prime 4173079 := 
  lucas 6 [2, 3, 7, 13, 7643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr7643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1929693069033055789 : Extra.Classified 1929693069033055789 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [224291, 2061673, 4173079] ⟨pr224291, pr2061673, pr4173079, trivial⟩ (by decide +kernel)⟩
theorem pr7561 : Nat.Prime 7561 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr16411861 : Nat.Prime 16411861 := 
  lucas 2 [2, 2, 3, 3, 5, 73, 1249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr73, pr1249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr22247 : Nat.Prime 22247 := 
  lucas 5 [2, 7, 7, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7302293433341 : Nat.Prime 7302293433341 := 
  lucas 3 [2, 2, 5, 22247, 16411861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr22247, pr16411861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1932442422732195599 : Extra.Classified 1932442422732195599 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 7561, 7302293433341] ⟨pr5, pr7, pr7561, pr7302293433341, trivial⟩ (by decide +kernel)⟩
theorem pr5039 : Nat.Prime 5039 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1693621 : Nat.Prime 1693621 := 
  lucas 2 [2, 2, 3, 3, 5, 97, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr97, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27397181894491 : Nat.Prime 27397181894491 := 
  lucas 10 [2, 3, 3, 5, 17, 97, 109, 1693621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr97, pr109, pr1693621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1932761593928762087 : Nat.Prime 1932761593928762087 := 
  lucas 5 [2, 7, 5039, 27397181894491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr5039, pr27397181894491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1932761593928762599 : Extra.Classified 1932761593928762599 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [1932761593928762087] ⟨pr1932761593928762087, trivial⟩ (by decide +kernel)⟩
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr147097 : Nat.Prime 147097 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr3211583 : Nat.Prime 3211583 := 
  lucas 5 [2, 11, 11, 23, 577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr23, pr577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1933033972302272821 : Nat.Prime 1933033972302272821 := 
  lucas 2 [2, 2, 3, 5, 47, 1451, 147097, 3211583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr47, pr1451, pr147097, pr3211583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1933033972302272837 : Extra.Classified 1933033972302272837 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1933033972302272821] ⟨pr1933033972302272821, trivial⟩ (by decide +kernel)⟩
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr3471997 : Nat.Prime 3471997 := 
  lucas 5 [2, 2, 3, 11, 29, 907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr29, pr907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr19222603 : Nat.Prime 19222603 := 
  lucas 11 [2, 3, 7, 7, 151, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr151, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr692013709 : Nat.Prime 692013709 := 
  lucas 2 [2, 2, 3, 3, 19222603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19222603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1934148964893549149 : Extra.Classified 1934148964893549149 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 23, 3471997, 692013709] ⟨pr5, pr7, pr23, pr3471997, pr692013709, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr22619 : Nat.Prime 22619 := 
  lucas 2 [2, 43, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4721 : Nat.Prime 4721 := by norm_num
theorem pr226609 : Nat.Prime 226609 := 
  lucas 7 [2, 2, 2, 2, 3, 4721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr4721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1949743837 : Nat.Prime 1949743837 := 
  lucas 2 [2, 2, 3, 3, 239, 226609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr239, pr226609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276338469150479399 : Nat.Prime 276338469150479399 := 
  lucas 11 [2, 13, 241, 22619, 1949743837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr241, pr22619, pr1949743837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1934369284053357841 : Extra.Classified 1934369284053357841 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 276338469150479399] ⟨pr7, pr276338469150479399, trivial⟩ (by decide +kernel)⟩
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr10564693 : Nat.Prime 10564693 := 
  lucas 2 [2, 2, 3, 757, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr757, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr47533 : Nat.Prime 47533 := 
  lucas 2 [2, 2, 3, 17, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11598053 : Nat.Prime 11598053 := 
  lucas 2 [2, 2, 61, 47533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr47533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1935114226529719099 : Extra.Classified 1935114226529719099 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [17, 929, 10564693, 11598053] ⟨pr17, pr929, pr10564693, pr11598053, trivial⟩ (by decide +kernel)⟩
theorem pr12007 : Nat.Prime 12007 := 
  lucas 13 [2, 3, 3, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr95455651 : Nat.Prime 95455651 := 
  lucas 2 [2, 3, 5, 5, 53, 12007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr53, pr12007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8819 : Nat.Prime 8819 := by norm_num
theorem pr4561 : Nat.Prime 4561 := by norm_num
theorem pr127709 : Nat.Prime 127709 := 
  lucas 2 [2, 2, 7, 4561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr4561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645050536945540927 : Nat.Prime 645050536945540927 := 
  lucas 3 [2, 3, 8819, 127709, 95455651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8819, pr127709, pr95455651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1935151610836626877 : Extra.Classified 1935151610836626877 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 645050536945540927] ⟨pr3, pr645050536945540927, trivial⟩ (by decide +kernel)⟩
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr240283 : Nat.Prime 240283 := 
  lucas 2 [2, 3, 3, 7, 1907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr1907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13399 : Nat.Prime 13399 := 
  lucas 3 [2, 3, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr160789 : Nat.Prime 160789 := 
  lucas 6 [2, 2, 3, 13399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr8063046107329 : Nat.Prime 8063046107329 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 139, 1879, 160789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr139, pr1879, pr160789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1937412907807335131 : Extra.Classified 1937412907807335131 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [240283, 8063046107329] ⟨pr240283, pr8063046107329, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2681389 : Nat.Prime 2681389 := 
  lucas 2 [2, 2, 3, 3, 211, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr211, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5927 : Nat.Prime 5927 := by norm_num
theorem pr72653167 : Nat.Prime 72653167 := 
  lucas 3 [2, 3, 3, 3, 227, 5927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr227, pr5927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr144579802331 : Nat.Prime 144579802331 := 
  lucas 2 [2, 5, 199, 72653167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr199, pr72653167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1938373457962588859 : Extra.Classified 1938373457962588859 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 2681389, 144579802331] ⟨pr5, pr2681389, pr144579802331, trivial⟩ (by decide +kernel)⟩
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr1209337 : Nat.Prime 1209337 := 
  lucas 5 [2, 2, 2, 3, 41, 1229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr1229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21061 : Nat.Prime 21061 := 
  lucas 7 [2, 2, 3, 3, 3, 3, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1010929 : Nat.Prime 1010929 := 
  lucas 7 [2, 2, 2, 2, 3, 21061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr21061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr776393473 : Nat.Prime 776393473 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 1010929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr1010929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1938872594889533081 : Extra.Classified 1938872594889533081 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 7, 59, 1209337, 776393473] ⟨pr5, pr7, pr59, pr1209337, pr776393473, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr54503 : Nat.Prime 54503 := 
  lucas 7 [2, 7, 17, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1717498537 : Nat.Prime 1717498537 := 
  lucas 7 [2, 2, 2, 3, 13, 101, 54503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr101, pr54503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3037 : Nat.Prime 3037 := by norm_num
theorem pr365123013980831 : Nat.Prime 365123013980831 := 
  lucas 14 [2, 5, 7, 3037, 1717498537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr3037, pr1717498537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1939168327252195489 : Extra.Classified 1939168327252195489 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [47, 113, 365123013980831] ⟨pr47, pr113, pr365123013980831, trivial⟩ (by decide +kernel)⟩
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr5015267 : Nat.Prime 5015267 := 
  lucas 2 [2, 983, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr983, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr220671749 : Nat.Prime 220671749 := 
  lucas 2 [2, 2, 11, 5015267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr5015267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr1255436219 : Nat.Prime 1255436219 := 
  lucas 2 [2, 67, 2707, 3461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr2707, pr3461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1939275143432739281 : Extra.Classified 1939275143432739281 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 220671749, 1255436219] ⟨pr7, pr220671749, pr1255436219, trivial⟩ (by decide +kernel)⟩
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr4363 : Nat.Prime 4363 := by norm_num
theorem pr376399 : Nat.Prime 376399 := 
  lucas 3 [2, 3, 3, 11, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85818973 : Nat.Prime 85818973 := 
  lucas 2 [2, 2, 3, 19, 376399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr376399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2917845083 : Nat.Prime 2917845083 := 
  lucas 2 [2, 17, 85818973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr85818973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr455183832949 : Nat.Prime 455183832949 := 
  lucas 2 [2, 2, 3, 13, 2917845083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr2917845083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1940289820703887927 : Extra.Classified 1940289820703887927 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [977, 4363, 455183832949] ⟨pr977, pr4363, pr455183832949, trivial⟩ (by decide +kernel)⟩
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr815977 : Nat.Prime 815977 := 
  lucas 10 [2, 2, 2, 3, 3, 7, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7127 : Nat.Prime 7127 := by norm_num
theorem pr138121261 : Nat.Prime 138121261 := 
  lucas 2 [2, 2, 3, 5, 17, 19, 7127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr19, pr7127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1941435179693210323 : Nat.Prime 1941435179693210323 := 
  lucas 2 [2, 3, 3, 3, 11, 29, 815977, 138121261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr29, pr815977, pr138121261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1941435179693210387 : Extra.Classified 1941435179693210387 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1941435179693210323] ⟨pr1941435179693210323, trivial⟩ (by decide +kernel)⟩
theorem pr4463 : Nat.Prime 4463 := by norm_num
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr209140471 : Nat.Prime 209140471 := 
  lucas 7 [2, 3, 3, 5, 7, 11, 103, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr103, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6274214131 : Nat.Prime 6274214131 := 
  lucas 2 [2, 3, 5, 209140471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr209140471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1941898053364718899 : Extra.Classified 1941898053364718899 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 4463, 9907, 6274214131] ⟨pr7, pr4463, pr9907, pr6274214131, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1924845032759446487, 1925771452588142149, 1925828986778308327, 1926410507288507783, 1927231762194297371, 1928216378420895523, 1929639817527402199, 1929645279509134349, 1929693069033055789, 1932442422732195599, 1932761593928762599, 1933033972302272837, 1934148964893549149, 1934369284053357841, 1935114226529719099, 1935151610836626877, 1937412907807335131, 1938373457962588859, 1938872594889533081, 1939168327252195489, 1939275143432739281, 1940289820703887927, 1941435179693210387, 1941898053364718899]
theorem checked : Safe Extra.Classified entries :=
  cons item1924845032759446487 (
  cons item1925771452588142149 (
  cons item1925828986778308327 (
  cons item1926410507288507783 (
  cons item1927231762194297371 (
  cons item1928216378420895523 (
  cons item1929639817527402199 (
  cons item1929645279509134349 (
  cons item1929693069033055789 (
  cons item1932442422732195599 (
  cons item1932761593928762599 (
  cons item1933033972302272837 (
  cons item1934148964893549149 (
  cons item1934369284053357841 (
  cons item1935114226529719099 (
  cons item1935151610836626877 (
  cons item1937412907807335131 (
  cons item1938373457962588859 (
  cons item1938872594889533081 (
  cons item1939168327252195489 (
  cons item1939275143432739281 (
  cons item1940289820703887927 (
  cons item1941435179693210387 (
  cons item1941898053364718899 (nil))))))))))))))))))))))))
end Sieve.Check15b117
