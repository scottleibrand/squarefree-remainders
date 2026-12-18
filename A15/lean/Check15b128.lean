import Extra
namespace Sieve.Check15b128
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3607 : Nat.Prime 3607 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr539663 : Nat.Prime 539663 := 
  lucas 5 [2, 239, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr82787 : Nat.Prime 82787 := 
  lucas 2 [2, 11, 53, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr1079873629 : Nat.Prime 1079873629 := 
  lucas 2 [2, 2, 3, 1087, 82787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1087, pr82787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2102043606985026517 : Extra.Classified 2102043606985026517 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [3607, 539663, 1079873629] ⟨pr3607, pr539663, pr1079873629, trivial⟩ (by decide +kernel)⟩
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1235701 : Nat.Prime 1235701 := 
  lucas 6 [2, 2, 3, 3, 5, 5, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr688511 : Nat.Prime 688511 := 
  lucas 13 [2, 5, 31, 2221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr2221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr355271677 : Nat.Prime 355271677 := 
  lucas 5 [2, 2, 3, 43, 688511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr688511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2102416814162839637 : Extra.Classified 2102416814162839637 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [4789, 1235701, 355271677] ⟨pr4789, pr1235701, pr355271677, trivial⟩ (by decide +kernel)⟩
theorem pr6143 : Nat.Prime 6143 := by norm_num
theorem pr5659 : Nat.Prime 5659 := by norm_num
theorem pr101863 : Nat.Prime 101863 := 
  lucas 3 [2, 3, 3, 5659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr1120141229 : Nat.Prime 1120141229 := 
  lucas 2 [2, 2, 31, 43, 421, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr43, pr421, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2102766334011415991 : Extra.Classified 2102766334011415991 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 6143, 101863, 1120141229] ⟨pr3, pr6143, pr101863, pr1120141229, trivial⟩ (by decide +kernel)⟩
theorem pr5479 : Nat.Prime 5479 := by norm_num
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr76776818070529 : Nat.Prime 76776818070529 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 653, 881, 1609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr653, pr881, pr1609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2103300931042144003 : Extra.Classified 2103300931042144003 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 5479, 76776818070529] ⟨pr5, pr5479, pr76776818070529, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr10717781 : Nat.Prime 10717781 := 
  lucas 2 [2, 2, 5, 331, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr331, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr55639 : Nat.Prime 55639 := 
  lucas 3 [2, 3, 3, 11, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr222557 : Nat.Prime 222557 := 
  lucas 2 [2, 2, 55639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr55639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6676711 : Nat.Prime 6676711 := 
  lucas 6 [2, 3, 5, 222557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr222557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200301331 : Nat.Prime 200301331 := 
  lucas 2 [2, 3, 5, 6676711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr6676711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5608437269 : Nat.Prime 5608437269 := 
  lucas 2 [2, 2, 7, 200301331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr200301331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2103850084048311307 : Extra.Classified 2103850084048311307 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 10717781, 5608437269] ⟨pr5, pr7, pr10717781, pr5608437269, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1057957 : Nat.Prime 1057957 := 
  lucas 2 [2, 2, 3, 131, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr131, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr73091 : Nat.Prime 73091 := 
  lucas 2 [2, 5, 7309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2131 : Nat.Prime 2131 := by norm_num
theorem pr94700207969 : Nat.Prime 94700207969 := 
  lucas 3 [2, 2, 2, 2, 2, 19, 2131, 73091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19, pr2131, pr73091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2103963706367448041 : Extra.Classified 2103963706367448041 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 1057957, 94700207969] ⟨pr3, pr7, pr1057957, pr94700207969, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr38557 : Nat.Prime 38557 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53440003 : Nat.Prime 53440003 := 
  lucas 11 [2, 3, 3, 7, 11, 38557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr38557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr6389 : Nat.Prime 6389 := by norm_num
theorem pr701501751198309871 : Nat.Prime 701501751198309871 := 
  lucas 6 [2, 3, 3, 5, 37, 617, 6389, 53440003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr37, pr617, pr6389, pr53440003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2104505253594929677 : Extra.Classified 2104505253594929677 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 701501751198309871] ⟨pr3, pr701501751198309871, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr8232883 : Nat.Prime 8232883 := 
  lucas 5 [2, 3, 7, 7, 41, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr41, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr378712619 : Nat.Prime 378712619 := 
  lucas 2 [2, 23, 8232883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr8232883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1290392051270129 : Nat.Prime 1290392051270129 := 
  lucas 3 [2, 2, 2, 2, 23, 47, 197, 378712619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr47, pr197, pr378712619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2104629435621596783 : Extra.Classified 2104629435621596783 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 233, 1290392051270129] ⟨pr7, pr233, pr1290392051270129, trivial⟩ (by decide +kernel)⟩
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr1849051 : Nat.Prime 1849051 := 
  lucas 3 [2, 3, 3, 5, 5, 7, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr7, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr269543 : Nat.Prime 269543 := 
  lucas 5 [2, 7, 13, 1481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr13, pr1481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr103480253131 : Nat.Prime 103480253131 := 
  lucas 3 [2, 3, 5, 67, 191, 269543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr67, pr191, pr269543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2104742920853417539 : Extra.Classified 2104742920853417539 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 1849051, 103480253131] ⟨pr11, pr1849051, pr103480253131, trivial⟩ (by decide +kernel)⟩
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr1693 : Nat.Prime 1693 := by norm_num
theorem pr10159 : Nat.Prime 10159 := 
  lucas 3 [2, 3, 1693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr311821 : Nat.Prime 311821 := 
  lucas 6 [2, 2, 3, 5, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr1149995849 : Nat.Prime 1149995849 := 
  lucas 3 [2, 2, 2, 461, 311821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr461, pr311821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16099941887 : Nat.Prime 16099941887 := 
  lucas 5 [2, 7, 1149995849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1149995849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2105498992867415833 : Extra.Classified 2105498992867415833 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 613, 10159, 16099941887] ⟨pr3, pr7, pr613, pr10159, pr16099941887, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr168673 : Nat.Prime 168673 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 7, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5693 : Nat.Prime 5693 := by norm_num
theorem pr307423 : Nat.Prime 307423 := 
  lucas 6 [2, 3, 3, 3, 5693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4918769 : Nat.Prime 4918769 := 
  lucas 3 [2, 2, 2, 2, 307423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr307423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1032941491 : Nat.Prime 1032941491 := 
  lucas 2 [2, 3, 5, 7, 4918769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr4918769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2497652525239 : Nat.Prime 2497652525239 := 
  lucas 3 [2, 3, 13, 31, 1032941491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr31, pr1032941491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2106432721948197427 : Extra.Classified 2106432721948197427 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 168673, 2497652525239] ⟨pr5, pr168673, pr2497652525239, trivial⟩ (by decide +kernel)⟩
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr11927 : Nat.Prime 11927 := 
  lucas 5 [2, 67, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr67, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2671649 : Nat.Prime 2671649 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 11927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr11927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr79033442063231 : Nat.Prime 79033442063231 := 
  lucas 26 [2, 5, 47, 113, 557, 2671649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr113, pr557, pr2671649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2107268665731932249 : Extra.Classified 2107268665731932249 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 13, 293, 79033442063231] ⟨pr7, pr13, pr293, pr79033442063231, trivial⟩ (by decide +kernel)⟩
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr63691 : Nat.Prime 63691 := 
  lucas 15 [2, 3, 5, 11, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3931 : Nat.Prime 3931 := by norm_num
theorem pr660409 : Nat.Prime 660409 := 
  lucas 17 [2, 2, 2, 3, 7, 3931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr3931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137365073 : Nat.Prime 137365073 := 
  lucas 3 [2, 2, 2, 2, 13, 660409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr660409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2107535814174538777 : Extra.Classified 2107535814174538777 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 11471, 63691, 137365073] ⟨pr3, pr7, pr11471, pr63691, pr137365073, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr58111 : Nat.Prime 58111 := 
  lucas 12 [2, 3, 5, 13, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16913787661 : Nat.Prime 16913787661 := 
  lucas 2 [2, 2, 3, 3, 3, 5, 7, 7, 11, 58111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr7, pr7, pr11, pr58111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4271 : Nat.Prime 4271 := by norm_num
theorem pr702738920910074369 : Nat.Prime 702738920910074369 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 4271, 16913787661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr4271, pr16913787661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2108216762730223139 : Extra.Classified 2108216762730223139 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 702738920910074369] ⟨pr3, pr702738920910074369, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr5557 : Nat.Prime 5557 := by norm_num
theorem pr22229 : Nat.Prime 22229 := 
  lucas 2 [2, 2, 5557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr122085451 : Nat.Prime 122085451 := 
  lucas 3 [2, 3, 3, 5, 5, 19, 109, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr19, pr109, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18068646749 : Nat.Prime 18068646749 := 
  lucas 2 [2, 2, 37, 122085451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr122085451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2108250082114903777 : Extra.Classified 2108250082114903777 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [29, 181, 22229, 18068646749] ⟨pr29, pr181, pr22229, pr18068646749, trivial⟩ (by decide +kernel)⟩
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr3214949 : Nat.Prime 3214949 := 
  lucas 2 [2, 2, 11, 31, 2357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr31, pr2357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257195921 : Nat.Prime 257195921 := 
  lucas 3 [2, 2, 2, 2, 5, 3214949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr3214949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr4759 : Nat.Prime 4759 := by norm_num
theorem pr546580669 : Nat.Prime 546580669 := 
  lucas 2 [2, 2, 3, 17, 563, 4759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr563, pr4759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2108674778463767299 : Extra.Classified 2108674778463767299 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 257195921, 546580669] ⟨pr3, pr5, pr257195921, pr546580669, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr3247903 : Nat.Prime 3247903 := 
  lucas 5 [2, 3, 3, 7, 149, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr149, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12991613 : Nat.Prime 12991613 := 
  lucas 2 [2, 2, 3247903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3247903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr597559 : Nat.Prime 597559 := 
  lucas 3 [2, 3, 13, 47, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr47, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276072259 : Nat.Prime 276072259 := 
  lucas 2 [2, 3, 7, 11, 597559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr597559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7730023253 : Nat.Prime 7730023253 := 
  lucas 3 [2, 2, 7, 276072259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr276072259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2108934882263519381 : Extra.Classified 2108934882263519381 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 12991613, 7730023253] ⟨pr3, pr7, pr12991613, pr7730023253, trivial⟩ (by decide +kernel)⟩
theorem pr5009 : Nat.Prime 5009 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr706109 : Nat.Prime 706109 := 
  lucas 2 [2, 2, 13, 37, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr37, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1412219 : Nat.Prime 1412219 := 
  lucas 2 [2, 706109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr706109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2824439 : Nat.Prime 2824439 := 
  lucas 7 [2, 1412219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1412219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr13147 : Nat.Prime 13147 := 
  lucas 2 [2, 3, 7, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4969567 : Nat.Prime 4969567 := 
  lucas 5 [2, 3, 3, 3, 7, 13147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr13147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149087011 : Nat.Prime 149087011 := 
  lucas 3 [2, 3, 5, 4969567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr4969567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109225625823505557 : Extra.Classified 2109225625823505557 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5009, 2824439, 149087011] ⟨pr5009, pr2824439, pr149087011, trivial⟩ (by decide +kernel)⟩
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr1314301 : Nat.Prime 1314301 := 
  lucas 6 [2, 2, 3, 5, 5, 13, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr13, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244459987 : Nat.Prime 244459987 := 
  lucas 3 [2, 3, 31, 1314301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr1314301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr70320870940447 : Nat.Prime 70320870940447 := 
  lucas 3 [2, 3, 3, 3, 7, 761, 244459987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr761, pr244459987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109274523858708021 : Extra.Classified 2109274523858708021 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 7, 857, 70320870940447] ⟨pr5, pr7, pr857, pr70320870940447, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr68111 : Nat.Prime 68111 := 
  lucas 7 [2, 5, 7, 7, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1231 : Nat.Prime 1231 := by norm_num
theorem pr167689283 : Nat.Prime 167689283 := 
  lucas 2 [2, 1231, 68111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1231, pr68111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109550768763593709 : Extra.Classified 2109550768763593709 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 79, 1187, 3833, 167689283] ⟨pr5, pr7, pr79, pr1187, pr3833, pr167689283, trivial⟩ (by decide +kernel)⟩
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr12589 : Nat.Prime 12589 := 
  lucas 2 [2, 2, 3, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr428027 : Nat.Prime 428027 := 
  lucas 2 [2, 17, 12589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr12589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr3797 : Nat.Prime 3797 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr24818760760204571 : Nat.Prime 24818760760204571 := 
  lucas 2 [2, 5, 1051, 1453, 3797, 428027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1051, pr1453, pr3797, pr428027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109594664617396727 : Extra.Classified 2109594664617396727 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 17, 24818760760204571] ⟨pr5, pr17, pr24818760760204571, trivial⟩ (by decide +kernel)⟩
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr8753 : Nat.Prime 8753 := by norm_num
theorem pr105037 : Nat.Prime 105037 := 
  lucas 5 [2, 2, 3, 8753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr8753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr22349 : Nat.Prime 22349 := 
  lucas 2 [2, 2, 37, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44699 : Nat.Prime 44699 := 
  lucas 2 [2, 22349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1586367511 : Nat.Prime 1586367511 := 
  lucas 7 [2, 3, 5, 7, 13, 13, 44699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr13, pr13, pr44699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109668045926059623 : Extra.Classified 2109668045926059623 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 1151, 105037, 1586367511] ⟨pr11, pr1151, pr105037, pr1586367511, trivial⟩ (by decide +kernel)⟩
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr19709 : Nat.Prime 19709 := 
  lucas 2 [2, 2, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr630689 : Nat.Prime 630689 := 
  lucas 3 [2, 2, 2, 2, 2, 19709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr11901371 : Nat.Prime 11901371 := 
  lucas 6 [2, 5, 13, 83, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr83, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109901984598978599 : Extra.Classified 2109901984598978599 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [181, 1553, 630689, 11901371] ⟨pr181, pr1553, pr630689, pr11901371, trivial⟩ (by decide +kernel)⟩
theorem pr8681 : Nat.Prime 8681 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr1370531 : Nat.Prime 1370531 := 
  lucas 2 [2, 5, 7, 7, 2797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr2797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10964249 : Nat.Prime 10964249 := 
  lucas 3 [2, 2, 2, 1370531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1370531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr2109982444934958973 : Nat.Prime 2109982444934958973 := 
  lucas 5 [2, 2, 3, 3, 3, 7, 7, 59, 71, 8681, 10964249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr7, pr59, pr71, pr8681, pr10964249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2109982444934959037 : Extra.Classified 2109982444934959037 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [2109982444934958973] ⟨pr2109982444934958973, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2102043606985026517, 2102416814162839637, 2102766334011415991, 2103300931042144003, 2103850084048311307, 2103963706367448041, 2104505253594929677, 2104629435621596783, 2104742920853417539, 2105498992867415833, 2106432721948197427, 2107268665731932249, 2107535814174538777, 2108216762730223139, 2108250082114903777, 2108674778463767299, 2108934882263519381, 2109225625823505557, 2109274523858708021, 2109550768763593709, 2109594664617396727, 2109668045926059623, 2109901984598978599, 2109982444934959037]
theorem checked : Safe Extra.Classified entries :=
  cons item2102043606985026517 (
  cons item2102416814162839637 (
  cons item2102766334011415991 (
  cons item2103300931042144003 (
  cons item2103850084048311307 (
  cons item2103963706367448041 (
  cons item2104505253594929677 (
  cons item2104629435621596783 (
  cons item2104742920853417539 (
  cons item2105498992867415833 (
  cons item2106432721948197427 (
  cons item2107268665731932249 (
  cons item2107535814174538777 (
  cons item2108216762730223139 (
  cons item2108250082114903777 (
  cons item2108674778463767299 (
  cons item2108934882263519381 (
  cons item2109225625823505557 (
  cons item2109274523858708021 (
  cons item2109550768763593709 (
  cons item2109594664617396727 (
  cons item2109668045926059623 (
  cons item2109901984598978599 (
  cons item2109982444934959037 (nil))))))))))))))))))))))))
end Sieve.Check15b128
