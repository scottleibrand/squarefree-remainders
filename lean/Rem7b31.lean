import Basic
namespace Sieve.Rem7b31
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item98403371550846331 : PrimeCert.Good 11 98403371550846331 :=
  composite 378407 (by decide +kernel)
theorem item98430280210562983 : PrimeCert.Good 11 98430280210562983 :=
  composite 43 (by decide +kernel)
theorem item98462575627485379 : PrimeCert.Good 11 98462575627485379 :=
  composite 1489 (by decide +kernel)
theorem item98537118931233907 : PrimeCert.Good 11 98537118931233907 :=
  composite 211 (by decide +kernel)
theorem item98538653095001683 : PrimeCert.Good 11 98538653095001683 :=
  composite 101 (by decide +kernel)
theorem item98578262690900539 : PrimeCert.Good 11 98578262690900539 :=
  composite 104053 (by decide +kernel)
theorem item98729712183044779 : PrimeCert.Good 11 98729712183044779 :=
  composite 31 (by decide +kernel)
theorem item98734920887962339 : PrimeCert.Good 11 98734920887962339 :=
  composite 61 (by decide +kernel)
theorem item98832968812525039 : PrimeCert.Good 11 98832968812525039 :=
  composite 1213 (by decide +kernel)
theorem item98840936089413403 : PrimeCert.Good 11 98840936089413403 :=
  composite 48809 (by decide +kernel)
theorem item98845587885883183 : PrimeCert.Good 11 98845587885883183 :=
  composite 41 (by decide +kernel)
theorem item98913994190778139 : PrimeCert.Good 11 98913994190778139 :=
  composite 19 (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr22079 : Nat.Prime 22079 := 
  lucas 7 [2, 7, 19, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr19, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr264949 : Nat.Prime 264949 := 
  lucas 2 [2, 2, 3, 22079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr22079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr1644667 : Nat.Prime 1644667 := 
  lucas 3 [2, 3, 269, 1019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr269, pr1019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9461 : Nat.Prime 9461 := by norm_num
theorem pr124481555897 : Nat.Prime 124481555897 := 
  lucas 3 [2, 2, 2, 9461, 1644667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr9461, pr1644667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98943791260062823 : PrimeCert.Good 11 98943791260062823 :=
  fun _ => ⟨6, by decide, by decide, success [3, 264949, 124481555897] ⟨pr3, pr264949, pr124481555897, trivial⟩ (by decide +kernel)⟩
theorem item98991091136929723 : PrimeCert.Good 11 98991091136929723 :=
  composite 449 (by decide +kernel)
theorem item99042380370509083 : PrimeCert.Good 11 99042380370509083 :=
  composite 101 (by decide +kernel)
theorem item99052931669709607 : PrimeCert.Good 11 99052931669709607 :=
  composite 179 (by decide +kernel)
theorem item99099911886470107 : PrimeCert.Good 11 99099911886470107 :=
  composite 2689 (by decide +kernel)
theorem item99134585045233207 : PrimeCert.Good 11 99134585045233207 :=
  composite 337440277 (by decide +kernel)
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr16519 : Nat.Prime 16519 := 
  lucas 3 [2, 3, 2753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr354553 : Nat.Prime 354553 := 
  lucas 7 [2, 2, 2, 3, 11, 17, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr17, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr7823 : Nat.Prime 7823 := by norm_num
theorem pr15647 : Nat.Prime 15647 := 
  lucas 5 [2, 7823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr99156973119004379 : Nat.Prime 99156973119004379 := 
  lucas 2 [2, 541, 15647, 16519, 354553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr541, pr15647, pr16519, pr354553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item99156973119006427 : PrimeCert.Good 11 99156973119006427 :=
  fun _ => ⟨11, by decide, by decide, success [99156973119004379] ⟨pr99156973119004379, trivial⟩ (by decide +kernel)⟩
theorem item99173754534750631 : PrimeCert.Good 11 99173754534750631 :=
  composite 701 (by decide +kernel)
theorem item99287290928307787 : PrimeCert.Good 11 99287290928307787 :=
  composite 4703 (by decide +kernel)
theorem item99319988091753223 : PrimeCert.Good 11 99319988091753223 :=
  composite 141152111 (by decide +kernel)
theorem item99346199464101823 : PrimeCert.Good 11 99346199464101823 :=
  composite 3593 (by decide +kernel)
theorem item99487082964664231 : PrimeCert.Good 11 99487082964664231 :=
  composite 61 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr23251 : Nat.Prime 23251 := 
  lucas 2 [2, 3, 5, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2511109 : Nat.Prime 2511109 := 
  lucas 6 [2, 2, 3, 3, 3, 23251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr23251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4621 : Nat.Prime 4621 := by norm_num
theorem pr116892817 : Nat.Prime 116892817 := 
  lucas 5 [2, 2, 2, 2, 3, 17, 31, 4621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr31, pr4621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item99506875028574031 : PrimeCert.Good 11 99506875028574031 :=
  fun _ => ⟨6, by decide, by decide, success [3, 113, 2511109, 116892817] ⟨pr3, pr113, pr2511109, pr116892817, trivial⟩ (by decide +kernel)⟩
theorem item99515820768957331 : PrimeCert.Good 11 99515820768957331 :=
  composite 461 (by decide +kernel)
theorem item99543310611609607 : PrimeCert.Good 11 99543310611609607 :=
  composite 67 (by decide +kernel)
theorem item99631458234742003 : PrimeCert.Good 11 99631458234742003 :=
  composite 359 (by decide +kernel)
theorem item99894234595848487 : PrimeCert.Good 11 99894234595848487 :=
  composite 41 (by decide +kernel)
theorem item99911416793206939 : PrimeCert.Good 11 99911416793206939 :=
  composite 613 (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr12601 : Nat.Prime 12601 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr13367 : Nat.Prime 13367 := 
  lucas 5 [2, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106937 : Nat.Prime 106937 := 
  lucas 3 [2, 2, 2, 13367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr117163 : Nat.Prime 117163 := 
  lucas 13 [2, 3, 3, 23, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item99937205497319587 : PrimeCert.Good 11 99937205497319587 :=
  fun _ => ⟨6, by decide, by decide, success [3, 211, 12601, 106937, 117163] ⟨pr3, pr211, pr12601, pr106937, pr117163, trivial⟩ (by decide +kernel)⟩
theorem item99984555050383879 : PrimeCert.Good 11 99984555050383879 :=
  composite 44959 (by decide +kernel)
theorem item100040691507130987 : PrimeCert.Good 11 100040691507130987 :=
  composite 53 (by decide +kernel)
theorem item100169231447668111 : PrimeCert.Good 11 100169231447668111 :=
  composite 70557653 (by decide +kernel)
theorem item100173275540039851 : PrimeCert.Good 11 100173275540039851 :=
  composite 10453 (by decide +kernel)
theorem item100202941111894639 : PrimeCert.Good 11 100202941111894639 :=
  composite 43 (by decide +kernel)
theorem item100228288032275407 : PrimeCert.Good 11 100228288032275407 :=
  composite 36943 (by decide +kernel)
theorem item100228556871619387 : PrimeCert.Good 11 100228556871619387 :=
  composite 43 (by decide +kernel)
theorem item100373306441314435 : PrimeCert.Good 11 100373306441314435 :=
  composite 5 (by decide +kernel)
theorem item100460907683503711 : PrimeCert.Good 11 100460907683503711 :=
  composite 509 (by decide +kernel)
theorem item100481479468102807 : PrimeCert.Good 11 100481479468102807 :=
  composite 4538329 (by decide +kernel)
theorem item100494778734286351 : PrimeCert.Good 11 100494778734286351 :=
  composite 23 (by decide +kernel)
theorem item100607474897092627 : PrimeCert.Good 11 100607474897092627 :=
  composite 67 (by decide +kernel)
theorem item100631226379503139 : PrimeCert.Good 11 100631226379503139 :=
  composite 34796561 (by decide +kernel)
theorem item100638289145508451 : PrimeCert.Good 11 100638289145508451 :=
  composite 2269 (by decide +kernel)
theorem item100687609281150187 : PrimeCert.Good 11 100687609281150187 :=
  composite 17 (by decide +kernel)
theorem item100703376372249151 : PrimeCert.Good 11 100703376372249151 :=
  composite 521 (by decide +kernel)
theorem item100712904535647907 : PrimeCert.Good 11 100712904535647907 :=
  composite 5881 (by decide +kernel)
theorem item100806765909388387 : PrimeCert.Good 11 100806765909388387 :=
  composite 323376139 (by decide +kernel)
theorem item100817273870161927 : PrimeCert.Good 11 100817273870161927 :=
  composite 13 (by decide +kernel)
theorem item100836511271191123 : PrimeCert.Good 11 100836511271191123 :=
  composite 23 (by decide +kernel)
theorem item100846758588150787 : PrimeCert.Good 11 100846758588150787 :=
  composite 560107 (by decide +kernel)
theorem item100915220942028007 : PrimeCert.Good 11 100915220942028007 :=
  composite 47 (by decide +kernel)
theorem item101018070862472383 : PrimeCert.Good 11 101018070862472383 :=
  composite 62047 (by decide +kernel)
theorem item101044596865500331 : PrimeCert.Good 11 101044596865500331 :=
  composite 157 (by decide +kernel)
theorem item101087721406864627 : PrimeCert.Good 11 101087721406864627 :=
  composite 31 (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr3067 : Nat.Prime 3067 := by norm_num
theorem pr30671 : Nat.Prime 30671 := 
  lucas 11 [2, 5, 3067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr3067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61343 : Nat.Prime 61343 := 
  lucas 5 [2, 30671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr30671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149661952309 : Nat.Prime 149661952309 := 
  lucas 6 [2, 2, 3, 3, 11, 61, 101, 61343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr61, pr101, pr61343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2693915141563 : Nat.Prime 2693915141563 := 
  lucas 2 [2, 3, 3, 149661952309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr149661952309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item101132268329418631 : PrimeCert.Good 11 101132268329418631 :=
  fun _ => ⟨11, by decide, by decide, success [7, 31, 173, 2693915141563] ⟨pr7, pr31, pr173, pr2693915141563, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr2195311 : Nat.Prime 2195311 := 
  lucas 15 [2, 3, 5, 13, 13, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr13, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94793 : Nat.Prime 94793 := 
  lucas 3 [2, 2, 2, 17, 17, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr17, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr9216723391 : Nat.Prime 9216723391 := 
  lucas 6 [2, 3, 5, 7, 463, 94793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr463, pr94793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item101167871221098007 : PrimeCert.Good 11 101167871221098007 :=
  fun _ => ⟨1, by decide, by decide, success [5, 2195311, 9216723391] ⟨pr5, pr2195311, pr9216723391, trivial⟩ (by decide +kernel)⟩
theorem item101180292329034151 : PrimeCert.Good 11 101180292329034151 :=
  composite 89 (by decide +kernel)
theorem item101224371167753803 : PrimeCert.Good 11 101224371167753803 :=
  composite 220901 (by decide +kernel)
theorem item101267614577863483 : PrimeCert.Good 11 101267614577863483 :=
  composite 61 (by decide +kernel)
theorem item101278180800507607 : PrimeCert.Good 11 101278180800507607 :=
  composite 13 (by decide +kernel)
theorem item101376989500677307 : PrimeCert.Good 11 101376989500677307 :=
  composite 167 (by decide +kernel)
theorem item101386188312839179 : PrimeCert.Good 11 101386188312839179 :=
  composite 3469 (by decide +kernel)
theorem item101439672245242927 : PrimeCert.Good 11 101439672245242927 :=
  composite 157 (by decide +kernel)
theorem item101489445931968151 : PrimeCert.Good 11 101489445931968151 :=
  composite 1917049 (by decide +kernel)
theorem item101541071937921739 : PrimeCert.Good 11 101541071937921739 :=
  composite 7933 (by decide +kernel)
theorem item101561919160742107 : PrimeCert.Good 11 101561919160742107 :=
  composite 37 (by decide +kernel)
theorem item101563987663486483 : PrimeCert.Good 11 101563987663486483 :=
  composite 1021 (by decide +kernel)
theorem item101727831695059231 : PrimeCert.Good 11 101727831695059231 :=
  composite 677 (by decide +kernel)
theorem item101758045760838727 : PrimeCert.Good 11 101758045760838727 :=
  composite 13 (by decide +kernel)
theorem item101769888659026183 : PrimeCert.Good 11 101769888659026183 :=
  composite 509 (by decide +kernel)
theorem item101773145990860387 : PrimeCert.Good 11 101773145990860387 :=
  composite 37 (by decide +kernel)
theorem item101867137420679107 : PrimeCert.Good 11 101867137420679107 :=
  composite 181 (by decide +kernel)
theorem item101976745095648403 : PrimeCert.Good 11 101976745095648403 :=
  composite 19937503 (by decide +kernel)
theorem item101981941126419103 : PrimeCert.Good 11 101981941126419103 :=
  composite 129652463 (by decide +kernel)
theorem item102077218451191183 : PrimeCert.Good 11 102077218451191183 :=
  composite 167 (by decide +kernel)
theorem item102092875911850507 : PrimeCert.Good 11 102092875911850507 :=
  composite 79 (by decide +kernel)
theorem item102321742844578651 : PrimeCert.Good 11 102321742844578651 :=
  composite 62969 (by decide +kernel)
theorem item102330168325066987 : PrimeCert.Good 11 102330168325066987 :=
  composite 17 (by decide +kernel)
theorem item102334699516386031 : PrimeCert.Good 11 102334699516386031 :=
  composite 2837 (by decide +kernel)
theorem item102365903295669283 : PrimeCert.Good 11 102365903295669283 :=
  composite 83 (by decide +kernel)
theorem item102382316454591727 : PrimeCert.Good 11 102382316454591727 :=
  composite 563 (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr165673 : Nat.Prime 165673 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr994039 : Nat.Prime 994039 := 
  lucas 3 [2, 3, 165673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr165673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr12197 : Nat.Prime 12197 := 
  lucas 2 [2, 2, 3049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr746529583 : Nat.Prime 746529583 := 
  lucas 3 [2, 3, 101, 101, 12197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr101, pr101, pr12197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34340360819 : Nat.Prime 34340360819 := 
  lucas 2 [2, 23, 746529583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr746529583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102406973784473887 : PrimeCert.Good 11 102406973784473887 :=
  fun _ => ⟨6, by decide, by decide, success [3, 994039, 34340360819] ⟨pr3, pr994039, pr34340360819, trivial⟩ (by decide +kernel)⟩
theorem item102461741715180031 : PrimeCert.Good 11 102461741715180031 :=
  composite 113 (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr4783 : Nat.Prime 4783 := by norm_num
theorem pr126950387 : Nat.Prime 126950387 := 
  lucas 2 [2, 23, 577, 4783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr577, pr4783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr819591698473 : Nat.Prime 819591698473 := 
  lucas 5 [2, 2, 2, 3, 269, 126950387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr269, pr126950387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102471091284983803 : PrimeCert.Good 11 102471091284983803 :=
  fun _ => ⟨5, by decide, by decide, success [7, 53, 337, 819591698473] ⟨pr7, pr53, pr337, pr819591698473, trivial⟩ (by decide +kernel)⟩
theorem item102472609017896503 : PrimeCert.Good 11 102472609017896503 :=
  composite 19 (by decide +kernel)
theorem item102485346791755831 : PrimeCert.Good 11 102485346791755831 :=
  composite 983 (by decide +kernel)
theorem item102551022597651307 : PrimeCert.Good 11 102551022597651307 :=
  composite 83 (by decide +kernel)
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr8663 : Nat.Prime 8663 := by norm_num
theorem pr34253503 : Nat.Prime 34253503 := 
  lucas 5 [2, 3, 659, 8663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr659, pr8663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr176192353 : Nat.Prime 176192353 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 7, 17, 53, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr17, pr53, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102598489965065551 : PrimeCert.Good 11 102598489965065551 :=
  fun _ => ⟨11, by decide, by decide, success [17, 34253503, 176192353] ⟨pr17, pr34253503, pr176192353, trivial⟩ (by decide +kernel)⟩
theorem item102655120296526207 : PrimeCert.Good 11 102655120296526207 :=
  composite 4363 (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr35729 : Nat.Prime 35729 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1428370746391 : Nat.Prime 1428370746391 := 
  lucas 3 [2, 3, 3, 5, 7, 23, 31, 89, 35729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr23, pr31, pr89, pr35729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr14677937789913917 : Nat.Prime 14677937789913917 := 
  lucas 2 [2, 2, 7, 367, 1428370746391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr367, pr1428370746391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102745564529397451 : PrimeCert.Good 11 102745564529397451 :=
  fun _ => ⟨5, by decide, by decide, success [7, 14677937789913917] ⟨pr7, pr14677937789913917, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [98403371550846331, 98430280210562983, 98462575627485379, 98537118931233907, 98538653095001683, 98578262690900539, 98729712183044779, 98734920887962339, 98832968812525039, 98840936089413403, 98845587885883183, 98913994190778139, 98943791260062823, 98991091136929723, 99042380370509083, 99052931669709607, 99099911886470107, 99134585045233207, 99156973119006427, 99173754534750631, 99287290928307787, 99319988091753223, 99346199464101823, 99487082964664231, 99506875028574031, 99515820768957331, 99543310611609607, 99631458234742003, 99894234595848487, 99911416793206939, 99937205497319587, 99984555050383879, 100040691507130987, 100169231447668111, 100173275540039851, 100202941111894639, 100228288032275407, 100228556871619387, 100373306441314435, 100460907683503711, 100481479468102807, 100494778734286351, 100607474897092627, 100631226379503139, 100638289145508451, 100687609281150187, 100703376372249151, 100712904535647907, 100806765909388387, 100817273870161927, 100836511271191123, 100846758588150787, 100915220942028007, 101018070862472383, 101044596865500331, 101087721406864627, 101132268329418631, 101167871221098007, 101180292329034151, 101224371167753803, 101267614577863483, 101278180800507607, 101376989500677307, 101386188312839179, 101439672245242927, 101489445931968151, 101541071937921739, 101561919160742107, 101563987663486483, 101727831695059231, 101758045760838727, 101769888659026183, 101773145990860387, 101867137420679107, 101976745095648403, 101981941126419103, 102077218451191183, 102092875911850507, 102321742844578651, 102330168325066987, 102334699516386031, 102365903295669283, 102382316454591727, 102406973784473887, 102461741715180031, 102471091284983803, 102472609017896503, 102485346791755831, 102551022597651307, 102598489965065551, 102655120296526207, 102745564529397451]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item98403371550846331 (
  cons item98430280210562983 (
  cons item98462575627485379 (
  cons item98537118931233907 (
  cons item98538653095001683 (
  cons item98578262690900539 (
  cons item98729712183044779 (
  cons item98734920887962339 (
  cons item98832968812525039 (
  cons item98840936089413403 (
  cons item98845587885883183 (
  cons item98913994190778139 (
  cons item98943791260062823 (
  cons item98991091136929723 (
  cons item99042380370509083 (
  cons item99052931669709607 (
  cons item99099911886470107 (
  cons item99134585045233207 (
  cons item99156973119006427 (
  cons item99173754534750631 (
  cons item99287290928307787 (
  cons item99319988091753223 (
  cons item99346199464101823 (
  cons item99487082964664231 (
  cons item99506875028574031 (
  cons item99515820768957331 (
  cons item99543310611609607 (
  cons item99631458234742003 (
  cons item99894234595848487 (
  cons item99911416793206939 (
  cons item99937205497319587 (
  cons item99984555050383879 (
  cons item100040691507130987 (
  cons item100169231447668111 (
  cons item100173275540039851 (
  cons item100202941111894639 (
  cons item100228288032275407 (
  cons item100228556871619387 (
  cons item100373306441314435 (
  cons item100460907683503711 (
  cons item100481479468102807 (
  cons item100494778734286351 (
  cons item100607474897092627 (
  cons item100631226379503139 (
  cons item100638289145508451 (
  cons item100687609281150187 (
  cons item100703376372249151 (
  cons item100712904535647907 (
  cons item100806765909388387 (
  cons item100817273870161927 (
  cons item100836511271191123 (
  cons item100846758588150787 (
  cons item100915220942028007 (
  cons item101018070862472383 (
  cons item101044596865500331 (
  cons item101087721406864627 (
  cons item101132268329418631 (
  cons item101167871221098007 (
  cons item101180292329034151 (
  cons item101224371167753803 (
  cons item101267614577863483 (
  cons item101278180800507607 (
  cons item101376989500677307 (
  cons item101386188312839179 (
  cons item101439672245242927 (
  cons item101489445931968151 (
  cons item101541071937921739 (
  cons item101561919160742107 (
  cons item101563987663486483 (
  cons item101727831695059231 (
  cons item101758045760838727 (
  cons item101769888659026183 (
  cons item101773145990860387 (
  cons item101867137420679107 (
  cons item101976745095648403 (
  cons item101981941126419103 (
  cons item102077218451191183 (
  cons item102092875911850507 (
  cons item102321742844578651 (
  cons item102330168325066987 (
  cons item102334699516386031 (
  cons item102365903295669283 (
  cons item102382316454591727 (
  cons item102406973784473887 (
  cons item102461741715180031 (
  cons item102471091284983803 (
  cons item102472609017896503 (
  cons item102485346791755831 (
  cons item102551022597651307 (
  cons item102598489965065551 (
  cons item102655120296526207 (
  cons item102745564529397451 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b31
