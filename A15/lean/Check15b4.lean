import Extra
namespace Sieve.Check15b4
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr3864979 : Nat.Prime 3864979 := 
  lucas 14 [2, 3, 3, 13, 83, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr83, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13566076291 : Nat.Prime 13566076291 := 
  lucas 2 [2, 3, 3, 3, 5, 13, 3864979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr13, pr3864979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr467595517598189 : Nat.Prime 467595517598189 := 
  lucas 2 [2, 2, 7, 1231, 13566076291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1231, pr13566076291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item270737804689353479 : Extra.Classified 270737804689353479 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 193, 467595517598189] ⟨pr3, pr193, pr467595517598189, trivial⟩ (by decide +kernel)⟩
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr7207 : Nat.Prime 7207 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr6151 : Nat.Prime 6151 := by norm_num
theorem pr405967 : Nat.Prime 405967 := 
  lucas 3 [2, 3, 11, 6151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr6151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr270958314478506341 : Nat.Prime 270958314478506341 := 
  lucas 2 [2, 2, 5, 7, 479, 1381, 7207, 405967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr479, pr1381, pr7207, pr405967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item270958314478506349 : Extra.Classified 270958314478506349 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [270958314478506341] ⟨pr270958314478506341, trivial⟩ (by decide +kernel)⟩
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr6427471 : Nat.Prime 6427471 := 
  lucas 3 [2, 3, 5, 7, 127, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr127, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr6182622919727 : Nat.Prime 6182622919727 := 
  lucas 5 [2, 11, 23, 1901, 6427471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr1901, pr6427471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49460983357817 : Nat.Prime 49460983357817 := 
  lucas 3 [2, 2, 2, 6182622919727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr6182622919727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item271293493717626277 : Extra.Classified 271293493717626277 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 1097, 49460983357817] ⟨pr5, pr1097, pr49460983357817, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr57059 : Nat.Prime 57059 := 
  lucas 2 [2, 47, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr250455418796111 : Nat.Prime 250455418796111 := 
  lucas 7 [2, 5, 11, 29, 947, 1453, 57059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr29, pr947, pr1453, pr57059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item271744129393780439 : Extra.Classified 271744129393780439 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 31, 250455418796111] ⟨pr5, pr7, pr31, pr250455418796111, trivial⟩ (by decide +kernel)⟩
theorem pr9437 : Nat.Prime 9437 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr60521 : Nat.Prime 60521 := 
  lucas 3 [2, 2, 2, 5, 17, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1163 : Nat.Prime 1163 := by norm_num
theorem pr48847 : Nat.Prime 48847 := 
  lucas 3 [2, 3, 7, 1163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr475965169 : Nat.Prime 475965169 := 
  lucas 37 [2, 2, 2, 2, 3, 7, 29, 48847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr29, pr48847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item271841164990404437 : Extra.Classified 271841164990404437 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [9437, 60521, 475965169] ⟨pr9437, pr60521, pr475965169, trivial⟩ (by decide +kernel)⟩
theorem pr3373 : Nat.Prime 3373 := by norm_num
theorem pr1237 : Nat.Prime 1237 := by norm_num
theorem pr44533 : Nat.Prime 44533 := 
  lucas 2 [2, 2, 3, 3, 1237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5953 : Nat.Prime 5953 := by norm_num
theorem pr23813 : Nat.Prime 23813 := 
  lucas 2 [2, 2, 5953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8483714633 : Nat.Prime 8483714633 := 
  lucas 3 [2, 2, 2, 23813, 44533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23813, pr44533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1493133775409 : Nat.Prime 1493133775409 := 
  lucas 6 [2, 2, 2, 2, 11, 8483714633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr8483714633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26876407957363 : Nat.Prime 26876407957363 := 
  lucas 2 [2, 3, 3, 1493133775409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1493133775409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item271962372120556709 : Extra.Classified 271962372120556709 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3373, 26876407957363] ⟨pr3, pr3373, pr26876407957363, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr22397 : Nat.Prime 22397 := 
  lucas 2 [2, 2, 11, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39418721 : Nat.Prime 39418721 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 11, 22397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr11, pr22397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5297 : Nat.Prime 5297 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr115177969 : Nat.Prime 115177969 := 
  lucas 34 [2, 2, 2, 2, 3, 3, 151, 5297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr151, pr5297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1151779691 : Nat.Prime 1151779691 := 
  lucas 2 [2, 5, 115177969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr115177969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2303559383 : Nat.Prime 2303559383 := 
  lucas 5 [2, 1151779691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1151779691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item272410093876227941 : Extra.Classified 272410093876227941 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 39418721, 2303559383] ⟨pr3, pr39418721, pr2303559383, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr8147 : Nat.Prime 8147 := by norm_num
theorem pr8069 : Nat.Prime 8069 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr13171 : Nat.Prime 13171 := 
  lucas 11 [2, 3, 5, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244436637701 : Nat.Prime 244436637701 := 
  lucas 2 [2, 2, 5, 5, 23, 8069, 13171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr23, pr8069, pr13171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item272825264366958487 : Extra.Classified 272825264366958487 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [137, 8147, 244436637701] ⟨pr137, pr8147, pr244436637701, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr200971 : Nat.Prime 200971 := 
  lucas 2 [2, 3, 3, 5, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16479623 : Nat.Prime 16479623 := 
  lucas 5 [2, 41, 200971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr200971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr34328307160349 : Nat.Prime 34328307160349 := 
  lucas 2 [2, 2, 31, 107, 157, 16479623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr107, pr157, pr16479623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6659691589107707 : Nat.Prime 6659691589107707 := 
  lucas 2 [2, 97, 34328307160349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr34328307160349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item273047355153415991 : Extra.Classified 273047355153415991 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [41, 6659691589107707] ⟨pr41, pr6659691589107707, trivial⟩ (by decide +kernel)⟩
theorem pr27743 : Nat.Prime 27743 := 
  lucas 5 [2, 11, 13, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55487 : Nat.Prime 55487 := 
  lucas 5 [2, 27743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr27743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr560641 : Nat.Prime 560641 := 
  lucas 38 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr10313 : Nat.Prime 10313 := 
  lucas 3 [2, 2, 2, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20627 : Nat.Prime 20627 := 
  lucas 2 [2, 10313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4926409652383 : Nat.Prime 4926409652383 := 
  lucas 5 [2, 3, 71, 20627, 560641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71, pr20627, pr560641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item273351692381775529 : Extra.Classified 273351692381775529 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [55487, 4926409652383] ⟨pr55487, pr4926409652383, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr3889 : Nat.Prime 3889 := by norm_num
theorem pr38891 : Nat.Prime 38891 := 
  lucas 2 [2, 5, 3889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233347 : Nat.Prime 233347 := 
  lucas 2 [2, 3, 38891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr38891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1831 : Nat.Prime 1831 := by norm_num
theorem pr29297 : Nat.Prime 29297 := 
  lucas 3 [2, 2, 2, 2, 1831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997 : Nat.Prime 1997 := by norm_num
theorem pr1053109963 : Nat.Prime 1053109963 := 
  lucas 2 [2, 3, 3, 1997, 29297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1997, pr29297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item273508676246749241 : Extra.Classified 273508676246749241 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 53, 233347, 1053109963] ⟨pr3, pr7, pr53, pr233347, pr1053109963, trivial⟩ (by decide +kernel)⟩
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr223903 : Nat.Prime 223903 := 
  lucas 6 [2, 3, 3, 7, 1777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr1777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr895613 : Nat.Prime 895613 := 
  lucas 2 [2, 2, 223903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr223903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75231493 : Nat.Prime 75231493 := 
  lucas 2 [2, 2, 3, 7, 895613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr895613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr50093 : Nat.Prime 50093 := 
  lucas 2 [2, 2, 7, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr3218359786737047 : Nat.Prime 3218359786737047 := 
  lucas 5 [2, 7, 61, 50093, 75231493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61, pr50093, pr75231493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item273560581872649003 : Extra.Classified 273560581872649003 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [5, 17, 3218359786737047] ⟨pr5, pr17, pr3218359786737047, trivial⟩ (by decide +kernel)⟩
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr385661 : Nat.Prime 385661 := 
  lucas 3 [2, 2, 5, 11, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr3156157065361 : Nat.Prime 3156157065361 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 13, 43, 61, 385661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr43, pr61, pr385661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883723978301081 : Nat.Prime 883723978301081 := 
  lucas 3 [2, 2, 2, 5, 7, 3156157065361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr3156157065361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item276605605208240401 : Extra.Classified 276605605208240401 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [313, 883723978301081] ⟨pr313, pr883723978301081, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr35999 : Nat.Prime 35999 := 
  lucas 13 [2, 41, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71999 : Nat.Prime 71999 := 
  lucas 7 [2, 35999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr35999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143999 : Nat.Prime 143999 := 
  lucas 7 [2, 71999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6343 : Nat.Prime 6343 := by norm_num
theorem pr18267713141 : Nat.Prime 18267713141 := 
  lucas 2 [2, 2, 5, 6343, 143999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr6343, pr143999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr11545194705113 : Nat.Prime 11545194705113 := 
  lucas 3 [2, 2, 2, 79, 18267713141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr79, pr18267713141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item277604206684442149 : Extra.Classified 277604206684442149 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 229, 11545194705113] ⟨pr3, pr5, pr7, pr229, pr11545194705113, trivial⟩ (by decide +kernel)⟩
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr37363 : Nat.Prime 37363 := 
  lucas 3 [2, 3, 13, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52691 : Nat.Prime 52691 := 
  lucas 2 [2, 5, 11, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr948439 : Nat.Prime 948439 := 
  lucas 3 [2, 3, 3, 52691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr52691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57407172698341 : Nat.Prime 57407172698341 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 5, 37363, 948439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr37363, pr948439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item278711823450445571 : Extra.Classified 278711823450445571 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 971, 57407172698341] ⟨pr5, pr971, pr57407172698341, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr7211 : Nat.Prime 7211 := by norm_num
theorem pr10181933 : Nat.Prime 10181933 := 
  lucas 2 [2, 2, 353, 7211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr353, pr7211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20363867 : Nat.Prime 20363867 := 
  lucas 2 [2, 10181933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr10181933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122183203 : Nat.Prime 122183203 := 
  lucas 2 [2, 3, 20363867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr20363867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733099219 : Nat.Prime 733099219 := 
  lucas 2 [2, 3, 122183203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr122183203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr2725033897112099 : Nat.Prime 2725033897112099 := 
  lucas 2 [2, 11, 13, 41, 317, 733099219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr41, pr317, pr733099219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item280678491402546199 : Extra.Classified 280678491402546199 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [103, 2725033897112099] ⟨pr103, pr2725033897112099, trivial⟩ (by decide +kernel)⟩
theorem pr4831 : Nat.Prime 4831 := by norm_num
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr171641 : Nat.Prime 171641 := 
  lucas 6 [2, 2, 2, 5, 7, 613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3089539 : Nat.Prime 3089539 := 
  lucas 3 [2, 3, 3, 171641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr171641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105044327 : Nat.Prime 105044327 := 
  lucas 10 [2, 17, 3089539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr3089539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr5295704701379 : Nat.Prime 5295704701379 := 
  lucas 2 [2, 7, 13, 277, 105044327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr277, pr105044327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item281419043535997823 : Extra.Classified 281419043535997823 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 4831, 5295704701379] ⟨pr11, pr4831, pr5295704701379, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr35753 : Nat.Prime 35753 := 
  lucas 3 [2, 2, 2, 41, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr13903 : Nat.Prime 13903 := 
  lucas 3 [2, 3, 7, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr57637 : Nat.Prime 57637 := 
  lucas 2 [2, 2, 3, 3, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr345823 : Nat.Prime 345823 := 
  lucas 6 [2, 3, 57637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr57637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93857185816898323 : Nat.Prime 93857185816898323 := 
  lucas 2 [2, 3, 7, 13, 13903, 35753, 345823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr13903, pr35753, pr345823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item281571557450695033 : Extra.Classified 281571557450695033 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 93857185816898323] ⟨pr3, pr93857185816898323, trivial⟩ (by decide +kernel)⟩
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr581875621 : Nat.Prime 581875621 := 
  lucas 2 [2, 2, 3, 5, 23, 557, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr557, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3542458780649 : Nat.Prime 3542458780649 := 
  lucas 3 [2, 2, 2, 761, 581875621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr761, pr581875621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item281954921728195921 : Extra.Classified 281954921728195921 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 43, 617, 3542458780649] ⟨pr3, pr43, pr617, pr3542458780649, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr10357 : Nat.Prime 10357 := 
  lucas 2 [2, 2, 3, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8081 : Nat.Prime 8081 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr81043 : Nat.Prime 81043 := 
  lucas 5 [2, 3, 13, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17027620559 : Nat.Prime 17027620559 := 
  lucas 11 [2, 13, 8081, 81043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr8081, pr81043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34055241119 : Nat.Prime 34055241119 := 
  lucas 7 [2, 17027620559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17027620559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68110482239 : Nat.Prime 68110482239 := 
  lucas 7 [2, 34055241119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr34055241119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94526315449609283 : Nat.Prime 94526315449609283 := 
  lucas 2 [2, 67, 10357, 68110482239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr10357, pr68110482239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item283578946348828873 : Extra.Classified 283578946348828873 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 94526315449609283] ⟨pr3, pr94526315449609283, trivial⟩ (by decide +kernel)⟩
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr26839 : Nat.Prime 26839 := 
  lucas 3 [2, 3, 3, 3, 7, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr16333 : Nat.Prime 16333 := 
  lucas 2 [2, 2, 3, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751319 : Nat.Prime 751319 := 
  lucas 14 [2, 23, 16333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr16333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item283730850597604673 : Extra.Classified 283730850597604673 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [3, 5, 11, 53, 1609, 26839, 751319] ⟨pr3, pr5, pr11, pr53, pr1609, pr26839, pr751319, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr2833 : Nat.Prime 2833 := by norm_num
theorem pr3571 : Nat.Prime 3571 := by norm_num
theorem pr44021 : Nat.Prime 44021 := 
  lucas 2 [2, 2, 5, 31, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr212579 : Nat.Prime 212579 := 
  lucas 2 [2, 157, 677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr157, pr677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item284012819411899223 : Extra.Classified 284012819411899223 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 2833, 3571, 44021, 212579] ⟨pr3, pr2833, pr3571, pr44021, pr212579, trivial⟩ (by decide +kernel)⟩
theorem pr8161 : Nat.Prime 8161 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr58979 : Nat.Prime 58979 := 
  lucas 2 [2, 37, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12217057625459 : Nat.Prime 12217057625459 := 
  lucas 2 [2, 7, 7, 7, 37, 8161, 58979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr7, pr37, pr8161, pr58979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94950971865067349 : Nat.Prime 94950971865067349 := 
  lucas 2 [2, 2, 29, 67, 12217057625459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr67, pr12217057625459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item284852915595203071 : Extra.Classified 284852915595203071 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 94950971865067349] ⟨pr3, pr94950971865067349, trivial⟩ (by decide +kernel)⟩
theorem pr4517 : Nat.Prime 4517 := by norm_num
theorem pr433633 : Nat.Prime 433633 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 4517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr4517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr4229021 : Nat.Prime 4229021 := 
  lucas 2 [2, 2, 5, 19, 31, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr31, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541314689 : Nat.Prime 541314689 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 4229021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr4229021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82279832729 : Nat.Prime 82279832729 := 
  lucas 3 [2, 2, 2, 19, 541314689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr541314689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr658238661833 : Nat.Prime 658238661833 := 
  lucas 3 [2, 2, 2, 82279832729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr82279832729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item285434005646629417 : Extra.Classified 285434005646629417 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [433633, 658238661833] ⟨pr433633, pr658238661833, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [270737804689353479, 270958314478506349, 271293493717626277, 271744129393780439, 271841164990404437, 271962372120556709, 272410093876227941, 272825264366958487, 273047355153415991, 273351692381775529, 273508676246749241, 273560581872649003, 276605605208240401, 277604206684442149, 278711823450445571, 280678491402546199, 281419043535997823, 281571557450695033, 281954921728195921, 283578946348828873, 283730850597604673, 284012819411899223, 284852915595203071, 285434005646629417]
theorem checked : Safe Extra.Classified entries :=
  cons item270737804689353479 (
  cons item270958314478506349 (
  cons item271293493717626277 (
  cons item271744129393780439 (
  cons item271841164990404437 (
  cons item271962372120556709 (
  cons item272410093876227941 (
  cons item272825264366958487 (
  cons item273047355153415991 (
  cons item273351692381775529 (
  cons item273508676246749241 (
  cons item273560581872649003 (
  cons item276605605208240401 (
  cons item277604206684442149 (
  cons item278711823450445571 (
  cons item280678491402546199 (
  cons item281419043535997823 (
  cons item281571557450695033 (
  cons item281954921728195921 (
  cons item283578946348828873 (
  cons item283730850597604673 (
  cons item284012819411899223 (
  cons item284852915595203071 (
  cons item285434005646629417 (nil))))))))))))))))))))))))
end Sieve.Check15b4
