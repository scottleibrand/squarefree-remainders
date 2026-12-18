import Extra
namespace Sieve.Check15b28
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr18217 : Nat.Prime 18217 := 
  lucas 7 [2, 2, 2, 3, 3, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59751761 : Nat.Prime 59751761 := 
  lucas 3 [2, 2, 2, 2, 5, 41, 18217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr41, pr18217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5273 : Nat.Prime 5273 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr549077491 : Nat.Prime 549077491 := 
  lucas 3 [2, 3, 3, 5, 13, 89, 5273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr13, pr89, pr5273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item623358593241521377 : Extra.Classified 623358593241521377 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [19, 59751761, 549077491] ⟨pr19, pr59751761, pr549077491, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr318443 : Nat.Prime 318443 := 
  lucas 5 [2, 89, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5471 : Nat.Prime 5471 := by norm_num
theorem pr2850241904309 : Nat.Prime 2850241904309 := 
  lucas 2 [2, 2, 409, 5471, 318443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr409, pr5471, pr318443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5700483808619 : Nat.Prime 5700483808619 := 
  lucas 2 [2, 2850241904309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2850241904309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11400967617239 : Nat.Prime 11400967617239 := 
  lucas 7 [2, 5700483808619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5700483808619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item624259981881937829 : Extra.Classified 624259981881937829 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 47, 233, 11400967617239] ⟨pr5, pr47, pr233, pr11400967617239, trivial⟩ (by decide +kernel)⟩
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr1129127 : Nat.Prime 1129127 := 
  lucas 5 [2, 199, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr199, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr110654447 : Nat.Prime 110654447 := 
  lucas 5 [2, 7, 7, 1129127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr1129127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2281 : Nat.Prime 2281 := by norm_num
theorem pr13687 : Nat.Prime 13687 := 
  lucas 3 [2, 3, 2281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr972326601129139 : Nat.Prime 972326601129139 := 
  lucas 7 [2, 3, 107, 13687, 110654447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107, pr13687, pr110654447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item625206004526036441 : Extra.Classified 625206004526036441 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [643, 972326601129139] ⟨pr643, pr972326601129139, trivial⟩ (by decide +kernel)⟩
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr4397 : Nat.Prime 4397 := by norm_num
theorem pr263821 : Nat.Prime 263821 := 
  lucas 11 [2, 2, 3, 5, 4397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr4397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229438791997 : Nat.Prime 229438791997 := 
  lucas 2 [2, 2, 3, 23, 23, 137, 263821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr23, pr137, pr263821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item626708159880341807 : Extra.Classified 626708159880341807 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [467, 5849, 229438791997] ⟨pr467, pr5849, pr229438791997, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1050331 : Nat.Prime 1050331 := 
  lucas 3 [2, 3, 5, 157, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr157, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr306696653 : Nat.Prime 306696653 := 
  lucas 2 [2, 2, 73, 1050331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr73, pr1050331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10909 : Nat.Prime 10909 := 
  lucas 2 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3091476499721149 : Nat.Prime 3091476499721149 := 
  lucas 10 [2, 2, 3, 7, 11, 10909, 306696653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr10909, pr306696653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item627569729443401439 : Extra.Classified 627569729443401439 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 29, 3091476499721149] ⟨pr7, pr29, pr3091476499721149, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr5741 : Nat.Prime 5741 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr394223 : Nat.Prime 394223 := 
  lucas 5 [2, 439, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr439, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr166362107 : Nat.Prime 166362107 := 
  lucas 2 [2, 211, 394223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr211, pr394223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item628038014203211483 : Extra.Classified 628038014203211483 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 173, 181, 5741, 166362107] ⟨pr3, pr7, pr173, pr181, pr5741, pr166362107, trivial⟩ (by decide +kernel)⟩
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr842203 : Nat.Prime 842203 := 
  lucas 3 [2, 3, 3, 71, 659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr71, pr659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5053219 : Nat.Prime 5053219 := 
  lucas 2 [2, 3, 842203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr842203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr92753 : Nat.Prime 92753 := 
  lucas 3 [2, 2, 2, 2, 11, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29931260030981021 : Nat.Prime 29931260030981021 := 
  lucas 3 [2, 2, 5, 31, 103, 92753, 5053219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr103, pr92753, pr5053219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item628556460650601473 : Extra.Classified 628556460650601473 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 29931260030981021] ⟨pr3, pr7, pr29931260030981021, trivial⟩ (by decide +kernel)⟩
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr39769 : Nat.Prime 39769 := 
  lucas 13 [2, 2, 2, 3, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr51349 : Nat.Prime 51349 := 
  lucas 10 [2, 2, 3, 11, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr205397 : Nat.Prime 205397 := 
  lucas 2 [2, 2, 51349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr51349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176230627 : Nat.Prime 176230627 := 
  lucas 11 [2, 3, 11, 13, 205397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr205397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59213490673 : Nat.Prime 59213490673 := 
  lucas 11 [2, 2, 2, 2, 3, 7, 176230627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr176230627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item628747969923402403 : Extra.Classified 628747969923402403 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 89, 39769, 59213490673] ⟨pr3, pr89, pr39769, pr59213490673, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr10435387 : Nat.Prime 10435387 := 
  lucas 2 [2, 3, 13, 353, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr353, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41741549 : Nat.Prime 41741549 := 
  lucas 2 [2, 2, 10435387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr10435387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr6206884853203 : Nat.Prime 6206884853203 := 
  lucas 5 [2, 3, 3, 11, 751, 41741549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr751, pr41741549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr14660662023265487 : Nat.Prime 14660662023265487 := 
  lucas 5 [2, 1181, 6206884853203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1181, pr6206884853203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item630408467000417989 : Extra.Classified 630408467000417989 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [43, 14660662023265487] ⟨pr43, pr14660662023265487, trivial⟩ (by decide +kernel)⟩
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr5855279 : Nat.Prime 5855279 := 
  lucas 11 [2, 11, 13, 59, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr59, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr188681 : Nat.Prime 188681 := 
  lucas 3 [2, 2, 2, 5, 53, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr53, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19245463 : Nat.Prime 19245463 := 
  lucas 3 [2, 3, 17, 188681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr188681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item630486872178645379 : Extra.Classified 630486872178645379 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 373, 5855279, 19245463] ⟨pr3, pr5, pr373, pr5855279, pr19245463, trivial⟩ (by decide +kernel)⟩
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr10139 : Nat.Prime 10139 := 
  lucas 2 [2, 37, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9907 : Nat.Prime 9907 := by norm_num
theorem pr59443 : Nat.Prime 59443 := 
  lucas 2 [2, 3, 9907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr877423 : Nat.Prime 877423 := 
  lucas 3 [2, 3, 7, 13, 1607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr1607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item630877880483978087 : Extra.Classified 630877880483978087 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1193, 10139, 59443, 877423] ⟨pr1193, pr10139, pr59443, pr877423, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr63977 : Nat.Prime 63977 := 
  lucas 3 [2, 2, 2, 11, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7293379 : Nat.Prime 7293379 := 
  lucas 2 [2, 3, 19, 63977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr63977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr40577 : Nat.Prime 40577 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr412424629 : Nat.Prime 412424629 := 
  lucas 6 [2, 2, 3, 7, 11, 11, 40577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr11, pr40577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr90239073846941731 : Nat.Prime 90239073846941731 := 
  lucas 3 [2, 3, 5, 7293379, 412424629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7293379, pr412424629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item631673516928593141 : Extra.Classified 631673516928593141 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 90239073846941731] ⟨pr7, pr90239073846941731, trivial⟩ (by decide +kernel)⟩
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr6121 : Nat.Prime 6121 := by norm_num
theorem pr244841 : Nat.Prime 244841 := 
  lucas 3 [2, 2, 2, 5, 6121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr6121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43543 : Nat.Prime 43543 := 
  lucas 3 [2, 3, 3, 41, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr522517 : Nat.Prime 522517 := 
  lucas 2 [2, 2, 3, 43543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2090069 : Nat.Prime 2090069 := 
  lucas 2 [2, 2, 522517] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr522517, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr180130573578209 : Nat.Prime 180130573578209 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 244841, 2090069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr244841, pr2090069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item632438443833091807 : Extra.Classified 632438443833091807 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3511, 180130573578209] ⟨pr3511, pr180130573578209, trivial⟩ (by decide +kernel)⟩
theorem pr41801 : Nat.Prime 41801 := 
  lucas 3 [2, 2, 2, 5, 5, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17681 : Nat.Prime 17681 := 
  lucas 3 [2, 2, 2, 2, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5227 : Nat.Prime 5227 := by norm_num
theorem pr127167975713 : Nat.Prime 127167975713 := 
  lucas 3 [2, 2, 2, 2, 2, 43, 5227, 17681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr43, pr5227, pr17681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item632574077780714449 : Extra.Classified 632574077780714449 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 17, 41801, 127167975713] ⟨pr7, pr17, pr41801, pr127167975713, trivial⟩ (by decide +kernel)⟩
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr136013 : Nat.Prime 136013 := 
  lucas 2 [2, 2, 37, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr37273 : Nat.Prime 37273 := 
  lucas 5 [2, 2, 2, 3, 1553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229378043 : Nat.Prime 229378043 := 
  lucas 2 [2, 17, 181, 37273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr181, pr37273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr458756087 : Nat.Prime 458756087 := 
  lucas 5 [2, 229378043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr229378043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item632641070652209257 : Extra.Classified 632641070652209257 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [10139, 136013, 458756087] ⟨pr10139, pr136013, pr458756087, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr743 : Nat.Prime 743 := by norm_num
theorem pr277883 : Nat.Prime 277883 := 
  lucas 2 [2, 11, 17, 743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2617 : Nat.Prime 2617 := by norm_num
theorem pr141319 : Nat.Prime 141319 := 
  lucas 6 [2, 3, 3, 3, 2617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr4694617181 : Nat.Prime 4694617181 := 
  lucas 2 [2, 2, 5, 11, 151, 141319] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr151, pr141319, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item632708838462294283 : Extra.Classified 632708838462294283 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 97, 277883, 4694617181] ⟨pr5, pr97, pr277883, pr4694617181, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr2269 : Nat.Prime 2269 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr77354749 : Nat.Prime 77354749 := 
  lucas 10 [2, 2, 3, 3, 947, 2269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr947, pr2269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr309418997 : Nat.Prime 309418997 := 
  lucas 2 [2, 2, 77354749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr77354749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3544085191639 : Nat.Prime 3544085191639 := 
  lucas 3 [2, 3, 23, 83, 309418997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr83, pr309418997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14176340766557 : Nat.Prime 14176340766557 := 
  lucas 2 [2, 2, 3544085191639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3544085191639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr126679781089953353 : Nat.Prime 126679781089953353 := 
  lucas 3 [2, 2, 2, 1117, 14176340766557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1117, pr14176340766557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item633398905449766829 : Extra.Classified 633398905449766829 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 126679781089953353] ⟨pr5, pr126679781089953353, trivial⟩ (by decide +kernel)⟩
theorem pr2791 : Nat.Prime 2791 := by norm_num
theorem pr3329 : Nat.Prime 3329 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr270643843 : Nat.Prime 270643843 := 
  lucas 5 [2, 3, 3, 3, 3, 7, 17, 101, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr17, pr101, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3247726117 : Nat.Prime 3247726117 := 
  lucas 6 [2, 2, 3, 270643843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr270643843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item633683390751370271 : Extra.Classified 633683390751370271 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 2791, 3329, 3247726117] ⟨pr3, pr7, pr2791, pr3329, pr3247726117, trivial⟩ (by decide +kernel)⟩
theorem pr4297 : Nat.Prime 4297 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr22549 : Nat.Prime 22549 := 
  lucas 2 [2, 2, 3, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6465249281 : Nat.Prime 6465249281 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7, 22549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr22549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr388936466246399 : Nat.Prime 388936466246399 := 
  lucas 7 [2, 7, 4297, 6465249281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4297, pr6465249281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item634355376447876833 : Extra.Classified 634355376447876833 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 233, 388936466246399] ⟨pr7, pr233, pr388936466246399, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr10481677 : Nat.Prime 10481677 := 
  lucas 5 [2, 2, 3, 607, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr607, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5323 : Nat.Prime 5323 := by norm_num
theorem pr1213 : Nat.Prime 1213 := by norm_num
theorem pr64567991 : Nat.Prime 64567991 := 
  lucas 11 [2, 5, 1213, 5323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1213, pr5323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr129135983 : Nat.Prime 129135983 := 
  lucas 5 [2, 64567991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr64567991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item634820419892359327 : Extra.Classified 634820419892359327 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [7, 67, 10481677, 129135983] ⟨pr7, pr67, pr10481677, pr129135983, trivial⟩ (by decide +kernel)⟩
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr25121 : Nat.Prime 25121 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr954599 : Nat.Prime 954599 := 
  lucas 7 [2, 19, 25121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr25121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr8354287 : Nat.Prime 8354287 := 
  lucas 7 [2, 3, 3, 3, 71, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr71, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50125723 : Nat.Prime 50125723 := 
  lucas 2 [2, 3, 8354287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr8354287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item635016886179572891 : Extra.Classified 635016886179572891 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [23, 577, 954599, 50125723] ⟨pr23, pr577, pr954599, pr50125723, trivial⟩ (by decide +kernel)⟩
theorem pr2531 : Nat.Prime 2531 := by norm_num
theorem pr197419 : Nat.Prime 197419 := 
  lucas 12 [2, 3, 13, 2531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr2531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2699 : Nat.Prime 2699 := by norm_num
theorem pr45613 : Nat.Prime 45613 := 
  lucas 2 [2, 2, 3, 3, 7, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4431941533 : Nat.Prime 4431941533 := 
  lucas 5 [2, 2, 3, 3, 2699, 45613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr2699, pr45613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97502713727 : Nat.Prime 97502713727 := 
  lucas 5 [2, 11, 4431941533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr4431941533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item635213311961930237 : Extra.Classified 635213311961930237 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 11, 197419, 97502713727] ⟨pr3, pr11, pr197419, pr97502713727, trivial⟩ (by decide +kernel)⟩
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr23593 : Nat.Prime 23593 := 
  lucas 5 [2, 2, 2, 3, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4246741 : Nat.Prime 4246741 := 
  lucas 2 [2, 2, 3, 3, 5, 23593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr23593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr61101787 : Nat.Prime 61101787 := 
  lucas 2 [2, 3, 47, 389, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr389, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item636512937256187653 : Extra.Classified 636512937256187653 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 223, 4246741, 61101787] ⟨pr11, pr223, pr4246741, pr61101787, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr587 : Nat.Prime 587 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr420293 : Nat.Prime 420293 := 
  lucas 2 [2, 2, 179, 587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr179, pr587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5043517 : Nat.Prime 5043517 := 
  lucas 2 [2, 2, 3, 420293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr420293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr22093 : Nat.Prime 22093 := 
  lucas 6 [2, 2, 3, 7, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr795349 : Nat.Prime 795349 := 
  lucas 2 [2, 2, 3, 3, 22093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr22093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9544189 : Nat.Prime 9544189 := 
  lucas 2 [2, 2, 3, 795349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr795349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item637853839292920027 : Extra.Classified 637853839292920027 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 631, 5043517, 9544189] ⟨pr3, pr7, pr631, pr5043517, pr9544189, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [623358593241521377, 624259981881937829, 625206004526036441, 626708159880341807, 627569729443401439, 628038014203211483, 628556460650601473, 628747969923402403, 630408467000417989, 630486872178645379, 630877880483978087, 631673516928593141, 632438443833091807, 632574077780714449, 632641070652209257, 632708838462294283, 633398905449766829, 633683390751370271, 634355376447876833, 634820419892359327, 635016886179572891, 635213311961930237, 636512937256187653, 637853839292920027]
theorem checked : Safe Extra.Classified entries :=
  cons item623358593241521377 (
  cons item624259981881937829 (
  cons item625206004526036441 (
  cons item626708159880341807 (
  cons item627569729443401439 (
  cons item628038014203211483 (
  cons item628556460650601473 (
  cons item628747969923402403 (
  cons item630408467000417989 (
  cons item630486872178645379 (
  cons item630877880483978087 (
  cons item631673516928593141 (
  cons item632438443833091807 (
  cons item632574077780714449 (
  cons item632641070652209257 (
  cons item632708838462294283 (
  cons item633398905449766829 (
  cons item633683390751370271 (
  cons item634355376447876833 (
  cons item634820419892359327 (
  cons item635016886179572891 (
  cons item635213311961930237 (
  cons item636512937256187653 (
  cons item637853839292920027 (nil))))))))))))))))))))))))
end Sieve.Check15b28
