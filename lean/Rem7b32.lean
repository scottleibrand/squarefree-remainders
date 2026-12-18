import Basic
namespace Sieve.Rem7b32
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item102777011814810139 : PrimeCert.Good 11 102777011814810139 :=
  composite 167 (by decide +kernel)
theorem item102789269163824587 : PrimeCert.Good 11 102789269163824587 :=
  composite 1142279 (by decide +kernel)
theorem item102810760819016623 : PrimeCert.Good 11 102810760819016623 :=
  composite 5623 (by decide +kernel)
theorem item102849222604401151 : PrimeCert.Good 11 102849222604401151 :=
  composite 23 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr8196361 : Nat.Prime 8196361 := 
  lucas 7 [2, 2, 2, 3, 5, 167, 409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr167, pr409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2861 : Nat.Prime 2861 := by norm_num
theorem pr17167 : Nat.Prime 17167 := 
  lucas 3 [2, 3, 2861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68669 : Nat.Prime 68669 := 
  lucas 2 [2, 2, 17167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr824029 : Nat.Prime 824029 := 
  lucas 2 [2, 2, 3, 68669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr68669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19776697 : Nat.Prime 19776697 := 
  lucas 5 [2, 2, 2, 3, 824029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr824029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102931561979756827 : PrimeCert.Good 11 102931561979756827 :=
  fun _ => ⟨5, by decide, by decide, success [5, 127, 8196361, 19776697] ⟨pr5, pr127, pr8196361, pr19776697, trivial⟩ (by decide +kernel)⟩
theorem item102956224954177051 : PrimeCert.Good 11 102956224954177051 :=
  composite 103 (by decide +kernel)
theorem item102965571116805427 : PrimeCert.Good 11 102965571116805427 :=
  composite 4637 (by decide +kernel)
theorem item102992492066354503 : PrimeCert.Good 11 102992492066354503 :=
  composite 4735063 (by decide +kernel)
theorem item103004349161720623 : PrimeCert.Good 11 103004349161720623 :=
  composite 401 (by decide +kernel)
theorem item103028250426747307 : PrimeCert.Good 11 103028250426747307 :=
  composite 127 (by decide +kernel)
theorem item103050357773404003 : PrimeCert.Good 11 103050357773404003 :=
  composite 443 (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr278563 : Nat.Prime 278563 := 
  lucas 3 [2, 3, 17, 2731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr2731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr10091 : Nat.Prime 10091 := 
  lucas 2 [2, 5, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3457504456591 : Nat.Prime 3457504456591 := 
  lucas 3 [2, 3, 5, 41, 10091, 278563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41, pr10091, pr278563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item103078580364349531 : PrimeCert.Good 11 103078580364349531 :=
  fun _ => ⟨11, by decide, by decide, success [7, 4259, 3457504456591] ⟨pr7, pr4259, pr3457504456591, trivial⟩ (by decide +kernel)⟩
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2213 : Nat.Prime 2213 := by norm_num
theorem pr11463341 : Nat.Prime 11463341 := 
  lucas 2 [2, 2, 5, 7, 37, 2213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr37, pr2213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr12128214779 : Nat.Prime 12128214779 := 
  lucas 2 [2, 23, 23, 11463341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr23, pr11463341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr303302395193233 : Nat.Prime 303302395193233 := 
  lucas 5 [2, 2, 2, 2, 3, 521, 12128214779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr521, pr12128214779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1213209580772933 : Nat.Prime 1213209580772933 := 
  lucas 2 [2, 2, 303302395193233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr303302395193233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item103122814365699307 : PrimeCert.Good 11 103122814365699307 :=
  fun _ => ⟨1, by decide, by decide, success [5, 17, 1213209580772933] ⟨pr5, pr17, pr1213209580772933, trivial⟩ (by decide +kernel)⟩
theorem item103273650400788151 : PrimeCert.Good 11 103273650400788151 :=
  composite 1481 (by decide +kernel)
theorem item103311069283956031 : PrimeCert.Good 11 103311069283956031 :=
  composite 67 (by decide +kernel)
theorem item103425277710446683 : PrimeCert.Good 11 103425277710446683 :=
  composite 29 (by decide +kernel)
theorem item103537779731695339 : PrimeCert.Good 11 103537779731695339 :=
  composite 47501 (by decide +kernel)
theorem item103613377772415751 : PrimeCert.Good 11 103613377772415751 :=
  composite 1693 (by decide +kernel)
theorem item103632871200169903 : PrimeCert.Good 11 103632871200169903 :=
  composite 8269 (by decide +kernel)
theorem item103639668222574807 : PrimeCert.Good 11 103639668222574807 :=
  composite 122459219 (by decide +kernel)
theorem item103640670734348239 : PrimeCert.Good 11 103640670734348239 :=
  composite 595117 (by decide +kernel)
theorem item103693838212953223 : PrimeCert.Good 11 103693838212953223 :=
  composite 2857 (by decide +kernel)
theorem item103699338232985431 : PrimeCert.Good 11 103699338232985431 :=
  composite 157346419 (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr2017 : Nat.Prime 2017 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13901 : Nat.Prime 13901 := 
  lucas 2 [2, 2, 5, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4561363 : Nat.Prime 4561363 := 
  lucas 2 [2, 3, 3, 13, 101, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr101, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item103721175756063583 : PrimeCert.Good 11 103721175756063583 :=
  fun _ => ⟨1, by decide, by decide, success [811, 2017, 13901, 4561363] ⟨pr811, pr2017, pr13901, pr4561363, trivial⟩ (by decide +kernel)⟩
theorem item103836974020702603 : PrimeCert.Good 11 103836974020702603 :=
  composite 61 (by decide +kernel)
theorem item103845787122795379 : PrimeCert.Good 11 103845787122795379 :=
  composite 5261 (by decide +kernel)
theorem item103934534393940307 : PrimeCert.Good 11 103934534393940307 :=
  composite 101 (by decide +kernel)
theorem item103941172289109751 : PrimeCert.Good 11 103941172289109751 :=
  composite 23 (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr48095039 : Nat.Prime 48095039 := 
  lucas 11 [2, 173, 229, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr173, pr229, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr144541 : Nat.Prime 144541 := 
  lucas 2 [2, 2, 3, 3, 5, 11, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr102913193 : Nat.Prime 102913193 := 
  lucas 3 [2, 2, 2, 89, 144541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr89, pr144541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item103941894649940323 : PrimeCert.Good 11 103941894649940323 :=
  fun _ => ⟨8, by decide, by decide, success [3, 7, 48095039, 102913193] ⟨pr3, pr7, pr48095039, pr102913193, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr274259 : Nat.Prime 274259 := 
  lucas 2 [2, 241, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr241, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr548519 : Nat.Prime 548519 := 
  lucas 11 [2, 274259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr274259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr54631 : Nat.Prime 54631 := 
  lucas 6 [2, 3, 3, 5, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19557899 : Nat.Prime 19557899 := 
  lucas 2 [2, 179, 54631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr179, pr54631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39115799 : Nat.Prime 39115799 := 
  lucas 7 [2, 19557899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19557899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189633393553 : Nat.Prime 189633393553 := 
  lucas 10 [2, 2, 2, 2, 3, 101, 39115799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr101, pr39115799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104017519398298039 : PrimeCert.Good 11 104017519398298039 :=
  fun _ => ⟨5, by decide, by decide, success [548519, 189633393553] ⟨pr548519, pr189633393553, trivial⟩ (by decide +kernel)⟩
theorem item104111919606992623 : PrimeCert.Good 11 104111919606992623 :=
  composite 127 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr63241 : Nat.Prime 63241 := 
  lucas 7 [2, 2, 2, 3, 5, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6091 : Nat.Prime 6091 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr7443203 : Nat.Prime 7443203 := 
  lucas 2 [2, 13, 47, 6091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr47, pr6091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15062899229537 : Nat.Prime 15062899229537 := 
  lucas 3 [2, 2, 2, 2, 2, 63241, 7443203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr63241, pr7443203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104129822373789283 : PrimeCert.Good 11 104129822373789283 :=
  fun _ => ⟨1, by decide, by decide, success [31, 223, 15062899229537] ⟨pr31, pr223, pr15062899229537, trivial⟩ (by decide +kernel)⟩
theorem item104135526602294839 : PrimeCert.Good 11 104135526602294839 :=
  composite 43579 (by decide +kernel)
theorem item104150062197624787 : PrimeCert.Good 11 104150062197624787 :=
  composite 37 (by decide +kernel)
theorem item104160169303160587 : PrimeCert.Good 11 104160169303160587 :=
  composite 31 (by decide +kernel)
theorem item104215828793874631 : PrimeCert.Good 11 104215828793874631 :=
  composite 2281 (by decide +kernel)
theorem item104239455950434939 : PrimeCert.Good 11 104239455950434939 :=
  composite 389 (by decide +kernel)
theorem item104244994381978087 : PrimeCert.Good 11 104244994381978087 :=
  composite 11 (by decide +kernel)
theorem item104250261249520387 : PrimeCert.Good 11 104250261249520387 :=
  composite 46649 (by decide +kernel)
theorem pr3271 : Nat.Prime 3271 := by norm_num
theorem pr33301 : Nat.Prime 33301 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr13567 : Nat.Prime 13567 := 
  lucas 3 [2, 3, 7, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2279257 : Nat.Prime 2279257 := 
  lucas 11 [2, 2, 2, 3, 7, 13567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr13567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9117029 : Nat.Prime 9117029 := 
  lucas 2 [2, 2, 2279257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2279257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104275061489188951 : PrimeCert.Good 11 104275061489188951 :=
  fun _ => ⟨8, by decide, by decide, success [3, 5, 7, 3271, 33301, 9117029] ⟨pr3, pr5, pr7, pr3271, pr33301, pr9117029, trivial⟩ (by decide +kernel)⟩
theorem item104323068160962631 : PrimeCert.Good 11 104323068160962631 :=
  composite 10133 (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr13693 : Nat.Prime 13693 := 
  lucas 6 [2, 2, 3, 7, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54773 : Nat.Prime 54773 := 
  lucas 2 [2, 2, 13693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr44330319631693 : Nat.Prime 44330319631693 := 
  lucas 6 [2, 2, 3, 3, 47, 211, 2267, 54773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr47, pr211, pr2267, pr54773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3369104292008669 : Nat.Prime 3369104292008669 := 
  lucas 2 [2, 2, 19, 44330319631693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr44330319631693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104442233052270787 : PrimeCert.Good 11 104442233052270787 :=
  fun _ => ⟨11, by decide, by decide, success [31, 3369104292008669] ⟨pr31, pr3369104292008669, trivial⟩ (by decide +kernel)⟩
theorem item104458286670601579 : PrimeCert.Good 11 104458286670601579 :=
  composite 1567 (by decide +kernel)
theorem item104524031363841223 : PrimeCert.Good 11 104524031363841223 :=
  composite 61 (by decide +kernel)
theorem item104524842616676539 : PrimeCert.Good 11 104524842616676539 :=
  composite 463 (by decide +kernel)
theorem item104580420081820783 : PrimeCert.Good 11 104580420081820783 :=
  composite 23 (by decide +kernel)
theorem item104609380750352323 : PrimeCert.Good 11 104609380750352323 :=
  composite 41 (by decide +kernel)
theorem item104687681293052827 : PrimeCert.Good 11 104687681293052827 :=
  composite 46464647 (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr49193 : Nat.Prime 49193 := 
  lucas 3 [2, 2, 2, 11, 13, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr36943 : Nat.Prime 36943 := 
  lucas 3 [2, 3, 47, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr5129609437 : Nat.Prime 5129609437 := 
  lucas 5 [2, 2, 3, 3, 7, 19, 29, 36943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr19, pr29, pr36943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104721463969251523 : PrimeCert.Good 11 104721463969251523 :=
  fun _ => ⟨3, by decide, by decide, success [5, 83, 49193, 5129609437] ⟨pr5, pr83, pr49193, pr5129609437, trivial⟩ (by decide +kernel)⟩
theorem item104725133032316983 : PrimeCert.Good 11 104725133032316983 :=
  composite 198437 (by decide +kernel)
theorem item104726799607379083 : PrimeCert.Good 11 104726799607379083 :=
  composite 8286857 (by decide +kernel)
theorem pr3359 : Nat.Prime 3359 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr176303 : Nat.Prime 176303 := 
  lucas 15 [2, 7, 7, 7, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr7, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141042401 : Nat.Prime 141042401 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 176303] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr176303, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr225949926403 : Nat.Prime 225949926403 := 
  lucas 3 [2, 3, 3, 89, 141042401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr89, pr141042401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104737280784699427 : PrimeCert.Good 11 104737280784699427 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 23, 3359, 225949926403] ⟨pr2, pr3, pr23, pr3359, pr225949926403, trivial⟩ (by decide +kernel)⟩
theorem pr9511 : Nat.Prime 9511 := by norm_num
theorem pr3347873 : Nat.Prime 3347873 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 9511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr9511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr144479 : Nat.Prime 144479 := 
  lucas 11 [2, 29, 47, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr47, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162105439 : Nat.Prime 162105439 := 
  lucas 11 [2, 3, 11, 17, 144479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr17, pr144479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104742725519580703 : PrimeCert.Good 11 104742725519580703 :=
  fun _ => ⟨5, by decide, by decide, success [193, 3347873, 162105439] ⟨pr193, pr3347873, pr162105439, trivial⟩ (by decide +kernel)⟩
theorem item104829805341883987 : PrimeCert.Good 11 104829805341883987 :=
  composite 89 (by decide +kernel)
theorem item104900251877880127 : PrimeCert.Good 11 104900251877880127 :=
  composite 914819 (by decide +kernel)
theorem item104956992487299103 : PrimeCert.Good 11 104956992487299103 :=
  composite 19 (by decide +kernel)
theorem item104964229703569903 : PrimeCert.Good 11 104964229703569903 :=
  composite 3021241 (by decide +kernel)
theorem item104986333736536723 : PrimeCert.Good 11 104986333736536723 :=
  composite 2549 (by decide +kernel)
theorem item105005324790782287 : PrimeCert.Good 11 105005324790782287 :=
  composite 41 (by decide +kernel)
theorem item105034643696885407 : PrimeCert.Good 11 105034643696885407 :=
  composite 29841271 (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr27901 : Nat.Prime 27901 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr761689 : Nat.Prime 761689 := 
  lucas 7 [2, 2, 2, 3, 3, 71, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr214796299 : Nat.Prime 214796299 := 
  lucas 2 [2, 3, 47, 761689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr761689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6014296373 : Nat.Prime 6014296373 := 
  lucas 2 [2, 2, 7, 214796299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr214796299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12028592747 : Nat.Prime 12028592747 := 
  lucas 2 [2, 6014296373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6014296373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105045856831256839 : PrimeCert.Good 11 105045856831256839 :=
  fun _ => ⟨7, by decide, by decide, success [313, 27901, 12028592747] ⟨pr313, pr27901, pr12028592747, trivial⟩ (by decide +kernel)⟩
theorem item105049893370183351 : PrimeCert.Good 11 105049893370183351 :=
  composite 29 (by decide +kernel)
theorem item105057498396714487 : PrimeCert.Good 11 105057498396714487 :=
  composite 13 (by decide +kernel)
theorem item105096767747909407 : PrimeCert.Good 11 105096767747909407 :=
  composite 47 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr3461 : Nat.Prime 3461 := by norm_num
theorem pr3225653 : Nat.Prime 3225653 := 
  lucas 2 [2, 2, 233, 3461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr233, pr3461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6451307 : Nat.Prime 6451307 := 
  lucas 2 [2, 3225653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3225653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr2217352923743 : Nat.Prime 2217352923743 := 
  lucas 5 [2, 11, 17, 919, 6451307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr919, pr6451307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105104745938341951 : PrimeCert.Good 11 105104745938341951 :=
  fun _ => ⟨3, by decide, by decide, success [107, 443, 2217352923743] ⟨pr107, pr443, pr2217352923743, trivial⟩ (by decide +kernel)⟩
theorem item105126341948357227 : PrimeCert.Good 11 105126341948357227 :=
  composite 199 (by decide +kernel)
def entries : List ℕ := [102777011814810139, 102789269163824587, 102810760819016623, 102849222604401151, 102931561979756827, 102956224954177051, 102965571116805427, 102992492066354503, 103004349161720623, 103028250426747307, 103050357773404003, 103078580364349531, 103122814365699307, 103273650400788151, 103311069283956031, 103425277710446683, 103537779731695339, 103613377772415751, 103632871200169903, 103639668222574807, 103640670734348239, 103693838212953223, 103699338232985431, 103721175756063583, 103836974020702603, 103845787122795379, 103934534393940307, 103941172289109751, 103941894649940323, 104017519398298039, 104111919606992623, 104129822373789283, 104135526602294839, 104150062197624787, 104160169303160587, 104215828793874631, 104239455950434939, 104244994381978087, 104250261249520387, 104275061489188951, 104323068160962631, 104442233052270787, 104458286670601579, 104524031363841223, 104524842616676539, 104580420081820783, 104609380750352323, 104687681293052827, 104721463969251523, 104725133032316983, 104726799607379083, 104737280784699427, 104742725519580703, 104829805341883987, 104900251877880127, 104956992487299103, 104964229703569903, 104986333736536723, 105005324790782287, 105034643696885407, 105045856831256839, 105049893370183351, 105057498396714487, 105096767747909407, 105104745938341951, 105126341948357227]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item102777011814810139 (
  cons item102789269163824587 (
  cons item102810760819016623 (
  cons item102849222604401151 (
  cons item102931561979756827 (
  cons item102956224954177051 (
  cons item102965571116805427 (
  cons item102992492066354503 (
  cons item103004349161720623 (
  cons item103028250426747307 (
  cons item103050357773404003 (
  cons item103078580364349531 (
  cons item103122814365699307 (
  cons item103273650400788151 (
  cons item103311069283956031 (
  cons item103425277710446683 (
  cons item103537779731695339 (
  cons item103613377772415751 (
  cons item103632871200169903 (
  cons item103639668222574807 (
  cons item103640670734348239 (
  cons item103693838212953223 (
  cons item103699338232985431 (
  cons item103721175756063583 (
  cons item103836974020702603 (
  cons item103845787122795379 (
  cons item103934534393940307 (
  cons item103941172289109751 (
  cons item103941894649940323 (
  cons item104017519398298039 (
  cons item104111919606992623 (
  cons item104129822373789283 (
  cons item104135526602294839 (
  cons item104150062197624787 (
  cons item104160169303160587 (
  cons item104215828793874631 (
  cons item104239455950434939 (
  cons item104244994381978087 (
  cons item104250261249520387 (
  cons item104275061489188951 (
  cons item104323068160962631 (
  cons item104442233052270787 (
  cons item104458286670601579 (
  cons item104524031363841223 (
  cons item104524842616676539 (
  cons item104580420081820783 (
  cons item104609380750352323 (
  cons item104687681293052827 (
  cons item104721463969251523 (
  cons item104725133032316983 (
  cons item104726799607379083 (
  cons item104737280784699427 (
  cons item104742725519580703 (
  cons item104829805341883987 (
  cons item104900251877880127 (
  cons item104956992487299103 (
  cons item104964229703569903 (
  cons item104986333736536723 (
  cons item105005324790782287 (
  cons item105034643696885407 (
  cons item105045856831256839 (
  cons item105049893370183351 (
  cons item105057498396714487 (
  cons item105096767747909407 (
  cons item105104745938341951 (
  cons item105126341948357227 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b32
