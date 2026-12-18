import Extra
namespace Sieve.Check15b7
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr130513 : Nat.Prime 130513 := 
  lucas 5 [2, 2, 2, 2, 3, 2719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr2719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr6577 : Nat.Prime 6577 := by norm_num
theorem pr118387 : Nat.Prime 118387 := 
  lucas 2 [2, 3, 3, 6577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr81687031 : Nat.Prime 81687031 := 
  lucas 3 [2, 3, 5, 23, 118387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr118387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104202759167249923 : Nat.Prime 104202759167249923 := 
  lucas 5 [2, 3, 3, 3, 181, 130513, 81687031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr181, pr130513, pr81687031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item312608277501753865 : Extra.Classified 312608277501753865 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 104202759167249923] ⟨pr3, pr104202759167249923, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr7481 : Nat.Prime 7481 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr11827 : Nat.Prime 11827 := 
  lucas 2 [2, 3, 3, 3, 3, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr9551 : Nat.Prime 9551 := by norm_num
theorem pr16446823 : Nat.Prime 16446823 := 
  lucas 5 [2, 3, 7, 41, 9551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr41, pr9551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item312863377977451739 : Extra.Classified 312863377977451739 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 43, 7481, 11827, 16446823] ⟨pr5, pr43, pr7481, pr11827, pr16446823, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr231901 : Nat.Prime 231901 := 
  lucas 7 [2, 2, 3, 5, 5, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr56921 : Nat.Prime 56921 := 
  lucas 3 [2, 2, 2, 5, 1423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113843 : Nat.Prime 113843 := 
  lucas 2 [2, 56921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7058267 : Nat.Prime 7058267 := 
  lucas 2 [2, 31, 113843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr113843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item313632559049568439 : Extra.Classified 313632559049568439 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 31, 883, 231901, 7058267] ⟨pr7, pr31, pr883, pr231901, pr7058267, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr4231 : Nat.Prime 4231 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr1245397 : Nat.Prime 1245397 := 
  lucas 2 [2, 2, 3, 67, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr67, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94650173 : Nat.Prime 94650173 := 
  lucas 2 [2, 2, 19, 1245397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1245397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr125127528707 : Nat.Prime 125127528707 := 
  lucas 2 [2, 661, 94650173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr661, pr94650173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item315001671505793617 : Extra.Classified 315001671505793617 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 17, 4231, 125127528707] ⟨pr5, pr7, pr17, pr4231, pr125127528707, trivial⟩ (by decide +kernel)⟩
theorem pr3259 : Nat.Prime 3259 := by norm_num
theorem pr9029 : Nat.Prime 9029 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6959 : Nat.Prime 6959 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr102227711 : Nat.Prime 102227711 := 
  lucas 11 [2, 5, 13, 113, 6959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr113, pr6959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item315850776626208737 : Extra.Classified 315850776626208737 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 5, 7, 3259, 9029, 102227711] ⟨pr3, pr5, pr7, pr3259, pr9029, pr102227711, trivial⟩ (by decide +kernel)⟩
theorem pr7919 : Nat.Prime 7919 := by norm_num
theorem pr6414391 : Nat.Prime 6414391 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 7919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr7919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr6079 : Nat.Prime 6079 := by norm_num
theorem pr24317 : Nat.Prime 24317 := 
  lucas 2 [2, 2, 6079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5836081 : Nat.Prime 5836081 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 24317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr24317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16457748421 : Nat.Prime 16457748421 := 
  lucas 6 [2, 2, 3, 5, 47, 5836081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr47, pr5836081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item316699300055779841 : Extra.Classified 316699300055779841 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 6414391, 16457748421] ⟨pr3, pr6414391, pr16457748421, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr70009 : Nat.Prime 70009 := 
  lucas 19 [2, 2, 2, 3, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4451 : Nat.Prime 4451 := by norm_num
theorem pr115727 : Nat.Prime 115727 := 
  lucas 10 [2, 13, 4451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr4451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21756677 : Nat.Prime 21756677 := 
  lucas 2 [2, 2, 47, 115727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr115727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item316999202040155083 : Extra.Classified 316999202040155083 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 173, 401, 70009, 21756677] ⟨pr3, pr173, pr401, pr70009, pr21756677, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr7643 : Nat.Prime 7643 := by norm_num
theorem pr15287 : Nat.Prime 15287 := 
  lucas 5 [2, 7643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14822030609 : Nat.Prime 14822030609 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 787, 15287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr787, pr15287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr705083996070131 : Nat.Prime 705083996070131 := 
  lucas 2 [2, 5, 67, 71, 14822030609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr67, pr71, pr14822030609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr105762599410519651 : Nat.Prime 105762599410519651 := 
  lucas 2 [2, 3, 5, 5, 705083996070131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr705083996070131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item317287798231559017 : Extra.Classified 317287798231559017 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 105762599410519651] ⟨pr3, pr105762599410519651, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr5227 : Nat.Prime 5227 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr92297 : Nat.Prime 92297 := 
  lucas 3 [2, 2, 2, 83, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item317462195336295179 : Extra.Classified 317462195336295179 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 31, 43, 59, 2789, 5227, 92297] ⟨pr3, pr31, pr43, pr59, pr2789, pr5227, pr92297, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr8329 : Nat.Prime 8329 := by norm_num
theorem pr3761 : Nat.Prime 3761 := by norm_num
theorem pr41469776496961 : Nat.Prime 41469776496961 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 5, 7, 197, 3761, 8329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr197, pr3761, pr8329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item319607567462078491 : Extra.Classified 319607567462078491 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 367, 41469776496961] ⟨pr3, pr7, pr367, pr41469776496961, trivial⟩ (by decide +kernel)⟩
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr6752297 : Nat.Prime 6752297 := 
  lucas 3 [2, 2, 2, 19, 31, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr31, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr1355252401 : Nat.Prime 1355252401 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 5, 53, 7103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr53, pr7103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item320287335253028399 : Extra.Classified 320287335253028399 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 6752297, 1355252401] ⟨pr5, pr7, pr6752297, pr1355252401, trivial⟩ (by decide +kernel)⟩
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr23537 : Nat.Prime 23537 := 
  lucas 3 [2, 2, 2, 2, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr45155490883 : Nat.Prime 45155490883 := 
  lucas 2 [2, 3, 17, 53, 113, 193, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr53, pr113, pr193, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr320973086251777643 : Nat.Prime 320973086251777643 := 
  lucas 2 [2, 151, 23537, 45155490883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr23537, pr45155490883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item320973086251779691 : Extra.Classified 320973086251779691 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [320973086251777643] ⟨pr320973086251777643, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr358073 : Nat.Prime 358073 := 
  lucas 3 [2, 2, 2, 11, 13, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr249389250749 : Nat.Prime 249389250749 := 
  lucas 2 [2, 2, 11, 11, 1439, 358073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr1439, pr358073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr498778501499 : Nat.Prime 498778501499 := 
  lucas 2 [2, 249389250749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr249389250749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107068790688778339 : Nat.Prime 107068790688778339 := 
  lucas 3 [2, 3, 7, 19, 269, 498778501499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr269, pr498778501499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item321206372066335529 : Extra.Classified 321206372066335529 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 107068790688778339] ⟨pr3, pr107068790688778339, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr5021 : Nat.Prime 5021 := by norm_num
theorem pr853571 : Nat.Prime 853571 := 
  lucas 2 [2, 5, 17, 5021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr5021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr284261 : Nat.Prime 284261 := 
  lucas 2 [2, 2, 5, 61, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr61, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2274089 : Nat.Prime 2274089 := 
  lucas 3 [2, 2, 2, 284261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr284261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3610439344583341 : Nat.Prime 3610439344583341 := 
  lucas 2 [2, 2, 3, 5, 31, 853571, 2274089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr853571, pr2274089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item321329101667925541 : Extra.Classified 321329101667925541 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [89, 3610439344583341] ⟨pr89, pr3610439344583341, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr1223 : Nat.Prime 1223 := by norm_num
theorem pr8377 : Nat.Prime 8377 := by norm_num
theorem pr2889110023 : Nat.Prime 2889110023 := 
  lucas 5 [2, 3, 47, 1223, 8377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr1223, pr8377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr274800588947669 : Nat.Prime 274800588947669 := 
  lucas 2 [2, 2, 7, 43, 79, 2889110023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr43, pr79, pr2889110023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item321791489657728591 : Extra.Classified 321791489657728591 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [1171, 274800588947669] ⟨pr1171, pr274800588947669, trivial⟩ (by decide +kernel)⟩
theorem pr59149 : Nat.Prime 59149 := 
  lucas 2 [2, 2, 3, 3, 31, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709789 : Nat.Prime 709789 := 
  lucas 2 [2, 2, 3, 59149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr59149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3119 : Nat.Prime 3119 := by norm_num
theorem pr6138193 : Nat.Prime 6138193 := 
  lucas 10 [2, 2, 2, 2, 3, 41, 3119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr41, pr3119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64954358327 : Nat.Prime 64954358327 := 
  lucas 5 [2, 11, 13, 37, 6138193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr37, pr6138193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item322727223297941023 : Extra.Classified 322727223297941023 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 709789, 64954358327] ⟨pr7, pr709789, pr64954358327, trivial⟩ (by decide +kernel)⟩
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr527053 : Nat.Prime 527053 := 
  lucas 2 [2, 2, 3, 167, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr167, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3162319 : Nat.Prime 3162319 := 
  lucas 3 [2, 3, 527053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr527053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29946692906789 : Nat.Prime 29946692906789 := 
  lucas 2 [2, 2, 7, 41, 73, 113, 3162319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr41, pr73, pr113, pr3162319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9223581415291013 : Nat.Prime 9223581415291013 := 
  lucas 3 [2, 2, 7, 11, 29946692906789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr29946692906789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item322825349535185459 : Extra.Classified 322825349535185459 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 9223581415291013] ⟨pr5, pr7, pr9223581415291013, trivial⟩ (by decide +kernel)⟩
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr480125381 : Nat.Prime 480125381 := 
  lucas 2 [2, 2, 5, 7, 73, 109, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr73, pr109, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item323480075099633167 : Extra.Classified 323480075099633167 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 79, 503, 3391, 480125381] ⟨pr5, pr79, pr503, pr3391, pr480125381, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr15079201 : Nat.Prime 15079201 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 5, 5, 61, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr61, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1376449 : Nat.Prime 1376449 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 67, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr67, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr21461592809 : Nat.Prime 21461592809 := 
  lucas 3 [2, 2, 2, 1949, 1376449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1949, pr1376449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item323623671747066121 : Extra.Classified 323623671747066121 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [15079201, 21461592809] ⟨pr15079201, pr21461592809, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr5119 : Nat.Prime 5119 := by norm_num
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr22669 : Nat.Prime 22669 := 
  lucas 2 [2, 2, 3, 1889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item323781155007690577 : Extra.Classified 323781155007690577 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 79, 277, 3643, 5119, 22669] ⟨pr5, pr7, pr79, pr277, pr3643, pr5119, pr22669, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr12239 : Nat.Prime 12239 := 
  lucas 13 [2, 29, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr3887489 : Nat.Prime 3887489 := 
  lucas 6 [2, 2, 2, 2, 2, 2, 2, 11, 11, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr11, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7774979 : Nat.Prime 7774979 := 
  lucas 2 [2, 3887489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3887489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item323870048865365521 : Extra.Classified 323870048865365521 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 277, 1117, 12239, 7774979] ⟨pr11, pr277, pr1117, pr12239, pr7774979, trivial⟩ (by decide +kernel)⟩
theorem pr37643 : Nat.Prime 37643 := 
  lucas 2 [2, 11, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57593 : Nat.Prime 57593 := 
  lucas 3 [2, 2, 2, 23, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8984509 : Nat.Prime 8984509 := 
  lucas 6 [2, 2, 3, 13, 57593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr57593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35938037 : Nat.Prime 35938037 := 
  lucas 2 [2, 2, 8984509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8984509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2012530073 : Nat.Prime 2012530073 := 
  lucas 3 [2, 2, 2, 7, 35938037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr35938037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1363638051682903 : Nat.Prime 1363638051682903 := 
  lucas 3 [2, 3, 3, 37643, 2012530073] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37643, pr2012530073, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46363693757218703 : Nat.Prime 46363693757218703 := 
  lucas 10 [2, 17, 1363638051682903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr1363638051682903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item324545856300531049 : Extra.Classified 324545856300531049 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 46363693757218703] ⟨pr7, pr46363693757218703, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr34849 : Nat.Prime 34849 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr77357963 : Nat.Prime 77357963 := 
  lucas 2 [2, 11, 11, 373, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr373, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item324631278476873957 : Extra.Classified 324631278476873957 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [13, 59, 157, 34849, 77357963] ⟨pr13, pr59, pr157, pr34849, pr77357963, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr6053 : Nat.Prime 6053 := by norm_num
theorem pr12107 : Nat.Prime 12107 := 
  lucas 2 [2, 6053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr1231961 : Nat.Prime 1231961 := 
  lucas 3 [2, 2, 2, 5, 19, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr19, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6898981601 : Nat.Prime 6898981601 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 7, 1231961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr7, pr1231961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item324999550216711633 : Extra.Classified 324999550216711633 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 1297, 12107, 6898981601] ⟨pr3, pr1297, pr12107, pr6898981601, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [312608277501753865, 312863377977451739, 313632559049568439, 315001671505793617, 315850776626208737, 316699300055779841, 316999202040155083, 317287798231559017, 317462195336295179, 319607567462078491, 320287335253028399, 320973086251779691, 321206372066335529, 321329101667925541, 321791489657728591, 322727223297941023, 322825349535185459, 323480075099633167, 323623671747066121, 323781155007690577, 323870048865365521, 324545856300531049, 324631278476873957, 324999550216711633]
theorem checked : Safe Extra.Classified entries :=
  cons item312608277501753865 (
  cons item312863377977451739 (
  cons item313632559049568439 (
  cons item315001671505793617 (
  cons item315850776626208737 (
  cons item316699300055779841 (
  cons item316999202040155083 (
  cons item317287798231559017 (
  cons item317462195336295179 (
  cons item319607567462078491 (
  cons item320287335253028399 (
  cons item320973086251779691 (
  cons item321206372066335529 (
  cons item321329101667925541 (
  cons item321791489657728591 (
  cons item322727223297941023 (
  cons item322825349535185459 (
  cons item323480075099633167 (
  cons item323623671747066121 (
  cons item323781155007690577 (
  cons item323870048865365521 (
  cons item324545856300531049 (
  cons item324631278476873957 (
  cons item324999550216711633 (nil))))))))))))))))))))))))
end Sieve.Check15b7
