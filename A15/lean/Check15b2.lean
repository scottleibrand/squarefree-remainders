import Extra
namespace Sieve.Check15b2
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr619 : Nat.Prime 619 := by norm_num
theorem pr612811 : Nat.Prime 612811 := 
  lucas 2 [2, 3, 3, 5, 11, 619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3676867 : Nat.Prime 3676867 := 
  lucas 2 [2, 3, 612811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr612811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr300782428069 : Nat.Prime 300782428069 := 
  lucas 6 [2, 2, 3, 17, 401, 3676867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr401, pr3676867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item244792681431240881 : Extra.Classified 244792681431240881 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [359, 2267, 300782428069] ⟨pr359, pr2267, pr300782428069, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr25117 : Nat.Prime 25117 := 
  lucas 5 [2, 2, 3, 7, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19289857 : Nat.Prime 19289857 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 25117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr25117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item245776640485413431 : Extra.Classified 245776640485413431 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 41, 67, 661, 2339, 19289857] ⟨pr3, pr41, pr67, pr661, pr2339, pr19289857, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1949 : Nat.Prime 1949 := by norm_num
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr5779 : Nat.Prime 5779 := by norm_num
theorem pr23117 : Nat.Prime 23117 := 
  lucas 2 [2, 2, 5779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1155851 : Nat.Prime 1155851 := 
  lucas 6 [2, 5, 5, 23117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr23117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr221923393 : Nat.Prime 221923393 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 1155851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr1155851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item246112719050773709 : Extra.Classified 246112719050773709 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 29, 1949, 2803, 221923393] ⟨pr7, pr29, pr1949, pr2803, pr221923393, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr16651207349221 : Nat.Prime 16651207349221 := 
  lucas 2 [2, 2, 3, 5, 37, 1373, 1493, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr37, pr1373, pr1493, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1265491758540797 : Nat.Prime 1265491758540797 := 
  lucas 3 [2, 2, 19, 16651207349221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr16651207349221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item246770892915455423 : Extra.Classified 246770892915455423 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 13, 1265491758540797] ⟨pr3, pr5, pr13, pr1265491758540797, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr15679 : Nat.Prime 15679 := 
  lucas 11 [2, 3, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20173 : Nat.Prime 20173 := 
  lucas 2 [2, 2, 3, 41, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item247300134247457887 : Extra.Classified 247300134247457887 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 19, 59, 163, 389, 15679, 20173] ⟨pr11, pr19, pr59, pr163, pr389, pr15679, pr20173, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr1979 : Nat.Prime 1979 := by norm_num
theorem pr31608589 : Nat.Prime 31608589 := 
  lucas 2 [2, 2, 3, 11, 11, 11, 1979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr11, pr1979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4678071173 : Nat.Prime 4678071173 := 
  lucas 2 [2, 2, 37, 31608589] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr31608589, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr796422904918559 : Nat.Prime 796422904918559 := 
  lucas 7 [2, 23, 3701, 4678071173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr3701, pr4678071173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item247687523429672873 : Extra.Classified 247687523429672873 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [311, 796422904918559] ⟨pr311, pr796422904918559, trivial⟩ (by decide +kernel)⟩
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr112663 : Nat.Prime 112663 := 
  lucas 10 [2, 3, 3, 11, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr349051 : Nat.Prime 349051 := 
  lucas 10 [2, 3, 5, 5, 13, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11823966333150337 : Nat.Prime 11823966333150337 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 29, 112663, 349051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr29, pr112663, pr349051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item248303292996157141 : Extra.Classified 248303292996157141 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 11823966333150337] ⟨pr3, pr7, pr11823966333150337, trivial⟩ (by decide +kernel)⟩
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr5197 : Nat.Prime 5197 := by norm_num
theorem pr921989377 : Nat.Prime 921989377 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 11, 5197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr11, pr5197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr11963734155953 : Nat.Prime 11963734155953 := 
  lucas 3 [2, 2, 2, 2, 811, 921989377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr811, pr921989377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item248977271519538907 : Extra.Classified 248977271519538907 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 991, 11963734155953] ⟨pr3, pr7, pr991, pr11963734155953, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr2539 : Nat.Prime 2539 := by norm_num
theorem pr14983 : Nat.Prime 14983 := 
  lucas 3 [2, 3, 11, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4405003 : Nat.Prime 4405003 := 
  lucas 3 [2, 3, 7, 7, 14983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr14983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item249072573870658199 : Extra.Classified 249072573870658199 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 227, 2539, 2803, 4405003] ⟨pr5, pr7, pr227, pr2539, pr2803, pr4405003, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr179437 : Nat.Prime 179437 := 
  lucas 6 [2, 2, 3, 19, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr48188347531993 : Nat.Prime 48188347531993 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 347, 3583, 179437] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr347, pr3583, pr179437, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item249471075173127889 : Extra.Classified 249471075173127889 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [31, 167, 48188347531993] ⟨pr31, pr167, pr48188347531993, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr26737 : Nat.Prime 26737 := 
  lucas 10 [2, 2, 2, 2, 3, 557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106949 : Nat.Prime 106949 := 
  lucas 2 [2, 2, 26737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr26737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr16943 : Nat.Prime 16943 := 
  lucas 5 [2, 43, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr49935895638677161 : Nat.Prime 49935895638677161 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 53, 619, 16943, 106949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr53, pr619, pr16943, pr106949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item249679478193387853 : Extra.Classified 249679478193387853 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 49935895638677161] ⟨pr5, pr49935895638677161, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr9767 : Nat.Prime 9767 := by norm_num
theorem pr4817 : Nat.Prime 4817 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr11057 : Nat.Prime 11057 := 
  lucas 3 [2, 2, 2, 2, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr808399726833343 : Nat.Prime 808399726833343 := 
  lucas 3 [2, 3, 7, 37, 4817, 9767, 11057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr37, pr4817, pr9767, pr11057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item249795515591507083 : Extra.Classified 249795515591507083 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 103, 808399726833343] ⟨pr3, pr103, pr808399726833343, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr622577 : Nat.Prime 622577 := 
  lucas 3 [2, 2, 2, 2, 167, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr167, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4980617 : Nat.Prime 4980617 := 
  lucas 3 [2, 2, 2, 622577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr622577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7283 : Nat.Prime 7283 := by norm_num
theorem pr3670633 : Nat.Prime 3670633 := 
  lucas 5 [2, 2, 2, 3, 3, 7, 7283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr7283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr50412473623 : Nat.Prime 50412473623 := 
  lucas 5 [2, 3, 3, 7, 109, 3670633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr109, pr3670633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item251085223138765423 : Extra.Classified 251085223138765423 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [4980617, 50412473623] ⟨pr4980617, pr50412473623, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr59239 : Nat.Prime 59239 := 
  lucas 3 [2, 3, 3, 3, 1097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr592391 : Nat.Prime 592391 := 
  lucas 7 [2, 5, 59239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr59239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6774583477 : Nat.Prime 6774583477 := 
  lucas 5 [2, 2, 3, 953, 592391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr953, pr592391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40647500863 : Nat.Prime 40647500863 := 
  lucas 6 [2, 3, 6774583477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6774583477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9623 : Nat.Prime 9623 := by norm_num
theorem pr782301801609299 : Nat.Prime 782301801609299 := 
  lucas 2 [2, 9623, 40647500863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9623, pr40647500863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item251118878316584987 : Extra.Classified 251118878316584987 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 107, 782301801609299] ⟨pr3, pr107, pr782301801609299, trivial⟩ (by decide +kernel)⟩
theorem pr22751 : Nat.Prime 22751 := 
  lucas 21 [2, 5, 5, 5, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr819037 : Nat.Prime 819037 := 
  lucas 2 [2, 2, 3, 3, 22751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr22751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr39791 : Nat.Prime 39791 := 
  lucas 11 [2, 5, 23, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr23, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2696715653 : Nat.Prime 2696715653 := 
  lucas 2 [2, 2, 16943, 39791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr16943, pr39791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83930976134874119 : Nat.Prime 83930976134874119 := 
  lucas 11 [2, 19, 819037, 2696715653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr819037, pr2696715653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item251792928404622389 : Extra.Classified 251792928404622389 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 83930976134874119] ⟨pr3, pr83930976134874119, trivial⟩ (by decide +kernel)⟩
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr118189 : Nat.Prime 118189 := 
  lucas 13 [2, 2, 3, 3, 7, 7, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr7, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57203477 : Nat.Prime 57203477 := 
  lucas 2 [2, 2, 11, 11, 118189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr11, pr118189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr386817805553827 : Nat.Prime 386817805553827 := 
  lucas 2 [2, 3, 19, 23, 2579, 57203477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23, pr2579, pr57203477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item251818391415541441 : Extra.Classified 251818391415541441 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 31, 386817805553827] ⟨pr3, pr7, pr31, pr386817805553827, trivial⟩ (by decide +kernel)⟩
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr8123 : Nat.Prime 8123 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13633 : Nat.Prime 13633 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr545651 : Nat.Prime 545651 := 
  lucas 2 [2, 5, 5, 7, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item251915412233597323 : Extra.Classified 251915412233597323 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [11, 379, 8123, 13633, 545651] ⟨pr11, pr379, pr8123, pr13633, pr545651, trivial⟩ (by decide +kernel)⟩
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr28151 : Nat.Prime 28151 := 
  lucas 7 [2, 5, 5, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2729 : Nat.Prime 2729 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr44182511 : Nat.Prime 44182511 := 
  lucas 7 [2, 5, 1619, 2729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1619, pr2729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr795285199 : Nat.Prime 795285199 := 
  lucas 6 [2, 3, 3, 44182511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr44182511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item252156873374083399 : Extra.Classified 252156873374083399 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 1609, 28151, 795285199] ⟨pr7, pr1609, pr28151, pr795285199, trivial⟩ (by decide +kernel)⟩
theorem pr2459 : Nat.Prime 2459 := by norm_num
theorem pr187409 : Nat.Prime 187409 := 
  lucas 3 [2, 2, 2, 2, 13, 17, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr17, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr5003 : Nat.Prime 5003 := by norm_num
theorem pr330199 : Nat.Prime 330199 := 
  lucas 3 [2, 3, 11, 5003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr5003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr275385967 : Nat.Prime 275385967 := 
  lucas 3 [2, 3, 139, 330199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr330199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103219617379007 : Nat.Prime 103219617379007 := 
  lucas 5 [2, 187409, 275385967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr187409, pr275385967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item253817039134978229 : Extra.Classified 253817039134978229 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [2459, 103219617379007] ⟨pr2459, pr103219617379007, trivial⟩ (by decide +kernel)⟩
theorem pr11503 : Nat.Prime 11503 := 
  lucas 3 [2, 3, 3, 3, 3, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3593 : Nat.Prime 3593 := by norm_num
theorem pr71861 : Nat.Prime 71861 := 
  lucas 7 [2, 2, 5, 3593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4457 : Nat.Prime 4457 := by norm_num
theorem pr9921283 : Nat.Prime 9921283 := 
  lucas 2 [2, 3, 7, 53, 4457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr53, pr4457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item254234162405402167 : Extra.Classified 254234162405402167 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [31, 11503, 71861, 9921283] ⟨pr31, pr11503, pr71861, pr9921283, trivial⟩ (by decide +kernel)⟩
theorem pr68743 : Nat.Prime 68743 := 
  lucas 3 [2, 3, 3, 3, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274973 : Nat.Prime 274973 := 
  lucas 2 [2, 2, 68743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr68743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1422475253 : Nat.Prime 1422475253 := 
  lucas 2 [2, 2, 11, 89, 233, 1559] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr89, pr233, pr1559, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item254633629320803531 : Extra.Classified 254633629320803531 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 31, 274973, 1422475253] ⟨pr3, pr7, pr31, pr274973, pr1422475253, trivial⟩ (by decide +kernel)⟩
theorem pr4679 : Nat.Prime 4679 := by norm_num
theorem pr56149 : Nat.Prime 56149 := 
  lucas 6 [2, 2, 3, 4679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr4679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr770027663 : Nat.Prime 770027663 := 
  lucas 5 [2, 29, 31, 461, 929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr31, pr461, pr929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1540055327 : Nat.Prime 1540055327 := 
  lucas 5 [2, 770027663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr770027663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item254661708506604491 : Extra.Classified 254661708506604491 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 19, 31, 56149, 1540055327] ⟨pr5, pr19, pr31, pr56149, pr1540055327, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr182953 : Nat.Prime 182953 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 7, 11, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr11, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7872833497 : Nat.Prime 7872833497 := 
  lucas 5 [2, 2, 2, 3, 11, 163, 182953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr163, pr182953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item254824764861664687 : Extra.Classified 254824764861664687 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 43, 151, 997, 7872833497] ⟨pr5, pr43, pr151, pr997, pr7872833497, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr21137279 : Nat.Prime 21137279 := 
  lucas 7 [2, 83, 223, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr223, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr1276117 : Nat.Prime 1276117 := 
  lucas 2 [2, 2, 3, 19, 29, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr29, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr12056753417 : Nat.Prime 12056753417 := 
  lucas 3 [2, 2, 2, 1181, 1276117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1181, pr1276117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item254846960809332599 : Extra.Classified 254846960809332599 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [21137279, 12056753417] ⟨pr21137279, pr12056753417, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [244792681431240881, 245776640485413431, 246112719050773709, 246770892915455423, 247300134247457887, 247687523429672873, 248303292996157141, 248977271519538907, 249072573870658199, 249471075173127889, 249679478193387853, 249795515591507083, 251085223138765423, 251118878316584987, 251792928404622389, 251818391415541441, 251915412233597323, 252156873374083399, 253817039134978229, 254234162405402167, 254633629320803531, 254661708506604491, 254824764861664687, 254846960809332599]
theorem checked : Safe Extra.Classified entries :=
  cons item244792681431240881 (
  cons item245776640485413431 (
  cons item246112719050773709 (
  cons item246770892915455423 (
  cons item247300134247457887 (
  cons item247687523429672873 (
  cons item248303292996157141 (
  cons item248977271519538907 (
  cons item249072573870658199 (
  cons item249471075173127889 (
  cons item249679478193387853 (
  cons item249795515591507083 (
  cons item251085223138765423 (
  cons item251118878316584987 (
  cons item251792928404622389 (
  cons item251818391415541441 (
  cons item251915412233597323 (
  cons item252156873374083399 (
  cons item253817039134978229 (
  cons item254234162405402167 (
  cons item254633629320803531 (
  cons item254661708506604491 (
  cons item254824764861664687 (
  cons item254846960809332599 (nil))))))))))))))))))))))))
end Sieve.Check15b2
