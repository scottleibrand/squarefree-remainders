import Extra
namespace Sieve.Check15b42
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr48953 : Nat.Prime 48953 := 
  lucas 3 [2, 2, 2, 29, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr814241 : Nat.Prime 814241 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 7, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr27389438759 : Nat.Prime 27389438759 := 
  lucas 7 [2, 11, 11, 139, 814241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr139, pr814241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item848723358795383999 : Extra.Classified 848723358795383999 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 211, 48953, 27389438759] ⟨pr3, pr211, pr48953, pr27389438759, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1853443 : Nat.Prime 1853443 := 
  lucas 3 [2, 3, 3, 3, 3, 17, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr17, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1181183 : Nat.Prime 1181183 := 
  lucas 5 [2, 229, 2579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr229, pr2579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr458046230839 : Nat.Prime 458046230839 := 
  lucas 3 [2, 3, 7, 7, 1319, 1181183] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr1319, pr1181183, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item848962580224928933 : Extra.Classified 848962580224928933 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1853443, 458046230839] ⟨pr1853443, pr458046230839, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr1518623 : Nat.Prime 1518623 := 
  lucas 7 [2, 7, 67, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr67, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr341357 : Nat.Prime 341357 := 
  lucas 2 [2, 2, 61, 1399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61, pr1399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr322440191857643 : Nat.Prime 322440191857643 := 
  lucas 2 [2, 311, 341357, 1518623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr311, pr341357, pr1518623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item849629905544889337 : Extra.Classified 849629905544889337 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 17, 31, 322440191857643] ⟨pr5, pr17, pr31, pr322440191857643, trivial⟩ (by decide +kernel)⟩
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr329629 : Nat.Prime 329629 := 
  lucas 2 [2, 2, 3, 13, 2113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr2113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr632503 : Nat.Prime 632503 := 
  lucas 3 [2, 3, 3, 3, 13, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2578094878061 : Nat.Prime 2578094878061 := 
  lucas 2 [2, 2, 5, 13, 61, 257, 632503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr61, pr257, pr632503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item849814836560371417 : Extra.Classified 849814836560371417 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [329629, 2578094878061] ⟨pr329629, pr2578094878061, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr3001 : Nat.Prime 3001 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2565289 : Nat.Prime 2565289 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 41, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr41, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr5527474383503 : Nat.Prime 5527474383503 := 
  lucas 5 [2, 359, 3001, 2565289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr359, pr3001, pr2565289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item850241637144815987 : Extra.Classified 850241637144815987 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [193, 797, 5527474383503] ⟨pr193, pr797, pr5527474383503, trivial⟩ (by decide +kernel)⟩
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr37561 : Nat.Prime 37561 := 
  lucas 11 [2, 2, 2, 3, 5, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr295201 : Nat.Prime 295201 := 
  lucas 23 [2, 2, 2, 2, 2, 3, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79678689652547 : Nat.Prime 79678689652547 := 
  lucas 2 [2, 3593, 37561, 295201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3593, pr37561, pr295201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item850251297282329549 : Extra.Classified 850251297282329549 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3557, 79678689652547] ⟨pr3, pr3557, pr79678689652547, trivial⟩ (by decide +kernel)⟩
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr2058697 : Nat.Prime 2058697 := 
  lucas 15 [2, 2, 2, 3, 3, 3, 3, 3, 3, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8234789 : Nat.Prime 8234789 := 
  lucas 2 [2, 2, 2058697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2058697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr194377 : Nat.Prime 194377 := 
  lucas 5 [2, 2, 2, 3, 7, 13, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr13, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34458377053 : Nat.Prime 34458377053 := 
  lucas 2 [2, 2, 3, 11, 17, 79, 194377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr17, pr79, pr194377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item851272392941690483 : Extra.Classified 851272392941690483 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 8234789, 34458377053] ⟨pr3, pr8234789, pr34458377053, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2726701 : Nat.Prime 2726701 := 
  lucas 2 [2, 2, 3, 5, 5, 61, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr61, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4129 : Nat.Prime 4129 := by norm_num
theorem pr1429 : Nat.Prime 1429 := by norm_num
theorem pr35402047 : Nat.Prime 35402047 := 
  lucas 3 [2, 3, 1429, 4129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1429, pr4129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104082018181 : Nat.Prime 104082018181 := 
  lucas 2 [2, 2, 3, 5, 7, 7, 35402047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr7, pr35402047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item851401629168452707 : Extra.Classified 851401629168452707 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 2726701, 104082018181] ⟨pr3, pr2726701, pr104082018181, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr20323 : Nat.Prime 20323 := 
  lucas 2 [2, 3, 3, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4799 : Nat.Prime 4799 := by norm_num
theorem pr230353 : Nat.Prime 230353 := 
  lucas 10 [2, 2, 2, 2, 3, 4799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr4799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr131293 : Nat.Prime 131293 := 
  lucas 13 [2, 2, 3, 3, 7, 521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5988259812943 : Nat.Prime 5988259812943 := 
  lucas 5 [2, 3, 3, 11, 131293, 230353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr131293, pr230353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item851895829249084379 : Extra.Classified 851895829249084379 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 20323, 5988259812943] ⟨pr7, pr20323, pr5988259812943, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr10211 : Nat.Prime 10211 := 
  lucas 6 [2, 5, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr311398357589611 : Nat.Prime 311398357589611 := 
  lucas 3 [2, 3, 5, 631, 919, 1753, 10211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr631, pr919, pr1753, pr10211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item852297304722781691 : Extra.Classified 852297304722781691 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 17, 23, 311398357589611] ⟨pr7, pr17, pr23, pr311398357589611, trivial⟩ (by decide +kernel)⟩
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr8179 : Nat.Prime 8179 := by norm_num
theorem pr1910483537 : Nat.Prime 1910483537 := 
  lucas 3 [2, 2, 2, 2, 13, 1123, 8179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr1123, pr8179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr170487225507152233 : Nat.Prime 170487225507152233 := 
  lucas 15 [2, 2, 2, 3, 3, 7, 59, 3001, 1910483537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr59, pr3001, pr1910483537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item852436127535761677 : Extra.Classified 852436127535761677 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 170487225507152233] ⟨pr5, pr170487225507152233, trivial⟩ (by decide +kernel)⟩
theorem pr15569 : Nat.Prime 15569 := 
  lucas 3 [2, 2, 2, 2, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31139 : Nat.Prime 31139 := 
  lucas 2 [2, 15569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2304287 : Nat.Prime 2304287 := 
  lucas 5 [2, 37, 31139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr31139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35069 : Nat.Prime 35069 := 
  lucas 2 [2, 2, 11, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20620573 : Nat.Prime 20620573 := 
  lucas 2 [2, 2, 3, 7, 7, 35069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr35069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr206205731 : Nat.Prime 206205731 := 
  lucas 2 [2, 5, 20620573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr20620573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item852907147557490631 : Extra.Classified 852907147557490631 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 359, 2304287, 206205731] ⟨pr5, pr359, pr2304287, pr206205731, trivial⟩ (by decide +kernel)⟩
theorem pr2657 : Nat.Prime 2657 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr12893 : Nat.Prime 12893 := 
  lucas 3 [2, 2, 11, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2243383 : Nat.Prime 2243383 := 
  lucas 3 [2, 3, 29, 12893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr12893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49354427 : Nat.Prime 49354427 := 
  lucas 2 [2, 11, 2243383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2243383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr258617197481 : Nat.Prime 258617197481 := 
  lucas 3 [2, 2, 2, 5, 131, 49354427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr131, pr49354427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr321202559271403 : Nat.Prime 321202559271403 := 
  lucas 2 [2, 3, 3, 3, 23, 258617197481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr258617197481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item853435199984117899 : Extra.Classified 853435199984117899 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [2657, 321202559271403] ⟨pr2657, pr321202559271403, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr257025341 : Nat.Prime 257025341 := 
  lucas 2 [2, 2, 5, 11, 13, 13, 31, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr13, pr31, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr2462816817463 : Nat.Prime 2462816817463 := 
  lucas 3 [2, 3, 1597, 257025341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1597, pr257025341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3768109730718391 : Nat.Prime 3768109730718391 := 
  lucas 3 [2, 3, 3, 5, 17, 2462816817463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr17, pr2462816817463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item855360908873082949 : Extra.Classified 855360908873082949 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [227, 3768109730718391] ⟨pr227, pr3768109730718391, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr9127 : Nat.Prime 9127 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr1340171040253 : Nat.Prime 1340171040253 := 
  lucas 6 [2, 2, 3, 11, 19, 127, 461, 9127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr19, pr127, pr461, pr9127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item856228576762440499 : Extra.Classified 856228576762440499 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 191, 223, 1340171040253] ⟨pr3, pr5, pr191, pr223, pr1340171040253, trivial⟩ (by decide +kernel)⟩
theorem pr4987 : Nat.Prime 4987 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr192931 : Nat.Prime 192931 := 
  lucas 3 [2, 3, 5, 59, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr2602267 : Nat.Prime 2602267 := 
  lucas 3 [2, 3, 23, 109, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr109, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57234609101779 : Nat.Prime 57234609101779 := 
  lucas 7 [2, 3, 19, 192931, 2602267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr192931, pr2602267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item856286986771715683 : Extra.Classified 856286986771715683 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 4987, 57234609101779] ⟨pr3, pr4987, pr57234609101779, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr16069 : Nat.Prime 16069 := 
  lucas 2 [2, 2, 3, 13, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr8253521 : Nat.Prime 8253521 := 
  lucas 6 [2, 2, 2, 2, 5, 11, 83, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr11, pr83, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr841859143 : Nat.Prime 841859143 := 
  lucas 3 [2, 3, 17, 8253521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr8253521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr7622192680723 : Nat.Prime 7622192680723 := 
  lucas 2 [2, 3, 3, 503, 841859143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr503, pr841859143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item857367099305765273 : Extra.Classified 857367099305765273 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 16069, 7622192680723] ⟨pr7, pr16069, pr7622192680723, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr2153844421 : Nat.Prime 2153844421 := 
  lucas 2 [2, 2, 3, 5, 7, 13, 421, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr13, pr421, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item858925092655838807 : Extra.Classified 858925092655838807 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 173, 367, 571, 2153844421] ⟨pr11, pr173, pr367, pr571, pr2153844421, trivial⟩ (by decide +kernel)⟩
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr1514959 : Nat.Prime 1514959 := 
  lucas 3 [2, 3, 89, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr25123789 : Nat.Prime 25123789 := 
  lucas 2 [2, 2, 3, 3, 373, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr373, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189634359373 : Nat.Prime 189634359373 := 
  lucas 2 [2, 2, 3, 17, 37, 25123789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr37, pr25123789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item861864838324082377 : Extra.Classified 861864838324082377 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [3, 1514959, 189634359373] ⟨pr3, pr1514959, pr189634359373, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr2028401 : Nat.Prime 2028401 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 11, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr11, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25301 : Nat.Prime 25301 := 
  lucas 3 [2, 2, 5, 5, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103154353139011 : Nat.Prime 103154353139011 := 
  lucas 3 [2, 3, 5, 67, 25301, 2028401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr67, pr25301, pr2028401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item862886164007843399 : Extra.Classified 862886164007843399 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 239, 103154353139011] ⟨pr5, pr7, pr239, pr103154353139011, trivial⟩ (by decide +kernel)⟩
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr5647 : Nat.Prime 5647 := by norm_num
theorem pr97613048129 : Nat.Prime 97613048129 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 163, 1657, 5647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr163, pr1657, pr5647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr195226096259 : Nat.Prime 195226096259 := 
  lucas 2 [2, 97613048129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97613048129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr390452192519 : Nat.Prime 390452192519 := 
  lucas 7 [2, 195226096259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr195226096259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9370852620457 : Nat.Prime 9370852620457 := 
  lucas 7 [2, 2, 2, 3, 390452192519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr390452192519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item863833307111595823 : Extra.Classified 863833307111595823 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 13, 1013, 9370852620457] ⟨pr7, pr13, pr1013, pr9370852620457, trivial⟩ (by decide +kernel)⟩
theorem pr1960421 : Nat.Prime 1960421 := 
  lucas 2 [2, 2, 5, 7, 11, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr11, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr10331 : Nat.Prime 10331 := 
  lucas 2 [2, 5, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8831 : Nat.Prime 8831 := by norm_num
theorem pr4196720807 : Nat.Prime 4196720807 := 
  lucas 5 [2, 23, 8831, 10331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr8831, pr10331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item863870658123875483 : Extra.Classified 863870658123875483 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 1960421, 4196720807] ⟨pr3, pr5, pr7, pr1960421, pr4196720807, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr227951 : Nat.Prime 227951 := 
  lucas 11 [2, 5, 5, 47, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr47, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr4985251897841 : Nat.Prime 4985251897841 := 
  lucas 3 [2, 2, 2, 2, 5, 461, 593, 227951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr461, pr593, pr227951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59823022774093 : Nat.Prime 59823022774093 := 
  lucas 2 [2, 2, 3, 4985251897841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4985251897841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr957168364385489 : Nat.Prime 957168364385489 := 
  lucas 3 [2, 2, 2, 2, 59823022774093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr59823022774093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item864323033040096599 : Extra.Classified 864323033040096599 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 43, 957168364385489] ⟨pr3, pr7, pr43, pr957168364385489, trivial⟩ (by decide +kernel)⟩
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr5189 : Nat.Prime 5189 := by norm_num
theorem pr5657 : Nat.Prime 5657 := by norm_num
theorem pr23542046747 : Nat.Prime 23542046747 := 
  lucas 2 [2, 401, 5189, 5657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr401, pr5189, pr5657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr141252280483 : Nat.Prime 141252280483 := 
  lucas 2 [2, 3, 23542046747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23542046747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2972795495045219 : Nat.Prime 2972795495045219 := 
  lucas 2 [2, 17, 619, 141252280483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr619, pr141252280483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item865083489058159753 : Extra.Classified 865083489058159753 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 97, 2972795495045219] ⟨pr3, pr97, pr2972795495045219, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [848723358795383999, 848962580224928933, 849629905544889337, 849814836560371417, 850241637144815987, 850251297282329549, 851272392941690483, 851401629168452707, 851895829249084379, 852297304722781691, 852436127535761677, 852907147557490631, 853435199984117899, 855360908873082949, 856228576762440499, 856286986771715683, 857367099305765273, 858925092655838807, 861864838324082377, 862886164007843399, 863833307111595823, 863870658123875483, 864323033040096599, 865083489058159753]
theorem checked : Safe Extra.Classified entries :=
  cons item848723358795383999 (
  cons item848962580224928933 (
  cons item849629905544889337 (
  cons item849814836560371417 (
  cons item850241637144815987 (
  cons item850251297282329549 (
  cons item851272392941690483 (
  cons item851401629168452707 (
  cons item851895829249084379 (
  cons item852297304722781691 (
  cons item852436127535761677 (
  cons item852907147557490631 (
  cons item853435199984117899 (
  cons item855360908873082949 (
  cons item856228576762440499 (
  cons item856286986771715683 (
  cons item857367099305765273 (
  cons item858925092655838807 (
  cons item861864838324082377 (
  cons item862886164007843399 (
  cons item863833307111595823 (
  cons item863870658123875483 (
  cons item864323033040096599 (
  cons item865083489058159753 (nil))))))))))))))))))))))))
end Sieve.Check15b42
