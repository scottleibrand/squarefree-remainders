import Basic
namespace Sieve.Rem7b12
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item37365279677581507 : PrimeCert.Good 11 37365279677581507 :=
  composite 8147 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr6151 : Nat.Prime 6151 := by norm_num
theorem pr61511 : Nat.Prime 61511 := 
  lucas 7 [2, 5, 6151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr6151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr44893 : Nat.Prime 44893 := 
  lucas 5 [2, 2, 3, 3, 29, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82842399691 : Nat.Prime 82842399691 := 
  lucas 2 [2, 3, 5, 44893, 61511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr44893, pr61511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37372029033403303 : PrimeCert.Good 11 37372029033403303 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 23, 467, 82842399691] ⟨pr2, pr3, pr7, pr23, pr467, pr82842399691, trivial⟩ (by decide +kernel)⟩
theorem item37387030926401503 : PrimeCert.Good 11 37387030926401503 :=
  composite 1979 (by decide +kernel)
theorem item37411065492849115 : PrimeCert.Good 11 37411065492849115 :=
  composite 5 (by decide +kernel)
theorem item37418323319352403 : PrimeCert.Good 11 37418323319352403 :=
  composite 223 (by decide +kernel)
theorem item37459833078909931 : PrimeCert.Good 11 37459833078909931 :=
  composite 31 (by decide +kernel)
theorem item37484535148758079 : PrimeCert.Good 11 37484535148758079 :=
  composite 587 (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr30911 : Nat.Prime 30911 := 
  lucas 17 [2, 5, 11, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr42071 : Nat.Prime 42071 := 
  lucas 7 [2, 5, 7, 601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr200762813 : Nat.Prime 200762813 := 
  lucas 2 [2, 2, 1193, 42071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1193, pr42071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50592228877 : Nat.Prime 50592228877 := 
  lucas 5 [2, 2, 3, 3, 7, 200762813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr200762813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1214213493049 : Nat.Prime 1214213493049 := 
  lucas 13 [2, 2, 2, 3, 50592228877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr50592228877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37532553283638151 : PrimeCert.Good 11 37532553283638151 :=
  fun _ => ⟨9, by decide, by decide, success [30911, 1214213493049] ⟨pr30911, pr1214213493049, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr3821 : Nat.Prime 3821 := by norm_num
theorem pr343891 : Nat.Prime 343891 := 
  lucas 3 [2, 3, 3, 5, 3821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr3821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4126693 : Nat.Prime 4126693 := 
  lucas 5 [2, 2, 3, 343891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr343891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54967550761 : Nat.Prime 54967550761 := 
  lucas 13 [2, 2, 2, 3, 3, 5, 37, 4126693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr37, pr4126693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79812883704973 : Nat.Prime 79812883704973 := 
  lucas 2 [2, 2, 3, 11, 11, 54967550761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr54967550761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37591868225042539 : PrimeCert.Good 11 37591868225042539 :=
  fun _ => ⟨8, by decide, by decide, success [3, 157, 79812883704973] ⟨pr3, pr157, pr79812883704973, trivial⟩ (by decide +kernel)⟩
theorem item37603228141577779 : PrimeCert.Good 11 37603228141577779 :=
  composite 29 (by decide +kernel)
theorem item37626054622939087 : PrimeCert.Good 11 37626054622939087 :=
  composite 53 (by decide +kernel)
theorem item37744241422128739 : PrimeCert.Good 11 37744241422128739 :=
  composite 191 (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr80833 : Nat.Prime 80833 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr43579 : Nat.Prime 43579 := 
  lucas 2 [2, 3, 3, 3, 3, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84456103 : Nat.Prime 84456103 := 
  lucas 5 [2, 3, 17, 19, 43579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr43579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr844561031 : Nat.Prime 844561031 := 
  lucas 13 [2, 5, 84456103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr84456103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item37752426205809631 : PrimeCert.Good 11 37752426205809631 :=
  fun _ => ⟨9, by decide, by decide, success [7, 79, 80833, 844561031] ⟨pr7, pr79, pr80833, pr844561031, trivial⟩ (by decide +kernel)⟩
theorem item37771739193350131 : PrimeCert.Good 11 37771739193350131 :=
  composite 306005437 (by decide +kernel)
theorem item37775731686309079 : PrimeCert.Good 11 37775731686309079 :=
  composite 640363 (by decide +kernel)
theorem item37782171728913679 : PrimeCert.Good 11 37782171728913679 :=
  composite 281 (by decide +kernel)
theorem item37869252245291923 : PrimeCert.Good 11 37869252245291923 :=
  composite 139939 (by decide +kernel)
theorem item37984844073428683 : PrimeCert.Good 11 37984844073428683 :=
  composite 379 (by decide +kernel)
theorem item38041643844629251 : PrimeCert.Good 11 38041643844629251 :=
  composite 71 (by decide +kernel)
theorem item38076762296047903 : PrimeCert.Good 11 38076762296047903 :=
  composite 83 (by decide +kernel)
theorem item38083217952494527 : PrimeCert.Good 11 38083217952494527 :=
  composite 19763 (by decide +kernel)
theorem item38089317116538907 : PrimeCert.Good 11 38089317116538907 :=
  composite 43 (by decide +kernel)
theorem item38132105935587631 : PrimeCert.Good 11 38132105935587631 :=
  composite 11 (by decide +kernel)
theorem pr9817 : Nat.Prime 9817 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr37339 : Nat.Prime 37339 := 
  lucas 3 [2, 3, 7, 7, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr821459 : Nat.Prime 821459 := 
  lucas 2 [2, 11, 37339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr37339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr1576403 : Nat.Prime 1576403 := 
  lucas 2 [2, 503, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr503, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38137585172154631 : PrimeCert.Good 11 38137585172154631 :=
  fun _ => ⟨2, by decide, by decide, success [3, 9817, 821459, 1576403] ⟨pr3, pr9817, pr821459, pr1576403, trivial⟩ (by decide +kernel)⟩
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr20731 : Nat.Prime 20731 := 
  lucas 2 [2, 3, 5, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331697 : Nat.Prime 331697 := 
  lucas 3 [2, 2, 2, 2, 20731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr20731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr10181137 : Nat.Prime 10181137 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 157, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr157, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38153940269026723 : PrimeCert.Good 11 38153940269026723 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 7, 269, 331697, 10181137] ⟨pr2, pr3, pr7, pr269, pr331697, pr10181137, trivial⟩ (by decide +kernel)⟩
theorem item38174196985290907 : PrimeCert.Good 11 38174196985290907 :=
  composite 37 (by decide +kernel)
theorem item38273449217709787 : PrimeCert.Good 11 38273449217709787 :=
  composite 114586963 (by decide +kernel)
theorem pr2953 : Nat.Prime 2953 := by norm_num
theorem pr4177 : Nat.Prime 4177 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr1620677 : Nat.Prime 1620677 := 
  lucas 2 [2, 2, 97, 4177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr97, pr4177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr5730713873 : Nat.Prime 5730713873 := 
  lucas 3 [2, 2, 2, 2, 13, 17, 1620677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr13, pr17, pr1620677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4332419687989 : Nat.Prime 4332419687989 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 5730713873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr5730713873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38380906015894807 : PrimeCert.Good 11 38380906015894807 :=
  fun _ => ⟨8, by decide, by decide, success [3, 2953, 4332419687989] ⟨pr3, pr2953, pr4332419687989, trivial⟩ (by decide +kernel)⟩
theorem item38463752486240827 : PrimeCert.Good 11 38463752486240827 :=
  composite 569 (by decide +kernel)
theorem item38523696307992079 : PrimeCert.Good 11 38523696307992079 :=
  composite 173 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr20747 : Nat.Prime 20747 := 
  lucas 5 [2, 11, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr116483 : Nat.Prime 116483 := 
  lucas 2 [2, 139, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr18219571963 : Nat.Prime 18219571963 := 
  lucas 2 [2, 3, 131, 199, 116483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr131, pr199, pr116483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38556148870668823 : PrimeCert.Good 11 38556148870668823 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 17, 20747, 18219571963] ⟨pr2, pr3, pr17, pr20747, pr18219571963, trivial⟩ (by decide +kernel)⟩
theorem item38649310638217927 : PrimeCert.Good 11 38649310638217927 :=
  composite 19 (by decide +kernel)
theorem item38656394068110739 : PrimeCert.Good 11 38656394068110739 :=
  composite 857 (by decide +kernel)
theorem item38698196576143903 : PrimeCert.Good 11 38698196576143903 :=
  composite 509 (by decide +kernel)
theorem item38808970461693979 : PrimeCert.Good 11 38808970461693979 :=
  composite 10163 (by decide +kernel)
theorem item38958918208059427 : PrimeCert.Good 11 38958918208059427 :=
  composite 877313 (by decide +kernel)
theorem item38978996620060051 : PrimeCert.Good 11 38978996620060051 :=
  composite 41 (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr67607 : Nat.Prime 67607 := 
  lucas 5 [2, 7, 11, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13386187 : Nat.Prime 13386187 := 
  lucas 5 [2, 3, 3, 11, 67607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr67607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14537399083 : Nat.Prime 14537399083 := 
  lucas 2 [2, 3, 181, 13386187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr181, pr13386187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item38979840493803031 : PrimeCert.Good 11 38979840493803031 :=
  fun _ => ⟨6, by decide, by decide, success [3, 11, 193, 421, 14537399083] ⟨pr3, pr11, pr193, pr421, pr14537399083, trivial⟩ (by decide +kernel)⟩
theorem item39028027589332387 : PrimeCert.Good 11 39028027589332387 :=
  composite 89 (by decide +kernel)
theorem item39041072931577651 : PrimeCert.Good 11 39041072931577651 :=
  composite 11 (by decide +kernel)
theorem item39060105256566727 : PrimeCert.Good 11 39060105256566727 :=
  composite 43 (by decide +kernel)
theorem item39100045441141339 : PrimeCert.Good 11 39100045441141339 :=
  composite 89 (by decide +kernel)
theorem item39274018104500251 : PrimeCert.Good 11 39274018104500251 :=
  composite 59 (by decide +kernel)
theorem item39345175177043803 : PrimeCert.Good 11 39345175177043803 :=
  composite 569 (by decide +kernel)
theorem item39409906034898079 : PrimeCert.Good 11 39409906034898079 :=
  composite 29 (by decide +kernel)
theorem item39431397211492183 : PrimeCert.Good 11 39431397211492183 :=
  composite 239 (by decide +kernel)
theorem item39447948364401823 : PrimeCert.Good 11 39447948364401823 :=
  composite 23 (by decide +kernel)
theorem item39543698940086779 : PrimeCert.Good 11 39543698940086779 :=
  composite 971 (by decide +kernel)
theorem item39560819467341103 : PrimeCert.Good 11 39560819467341103 :=
  composite 83497 (by decide +kernel)
theorem item39590904608493487 : PrimeCert.Good 11 39590904608493487 :=
  composite 79 (by decide +kernel)
theorem item39592836646191187 : PrimeCert.Good 11 39592836646191187 :=
  composite 19 (by decide +kernel)
theorem item39629698101076903 : PrimeCert.Good 11 39629698101076903 :=
  composite 149 (by decide +kernel)
theorem item39631273479490723 : PrimeCert.Good 11 39631273479490723 :=
  composite 191 (by decide +kernel)
theorem item39687598292049187 : PrimeCert.Good 11 39687598292049187 :=
  composite 521 (by decide +kernel)
theorem item39781266457710751 : PrimeCert.Good 11 39781266457710751 :=
  composite 11801 (by decide +kernel)
theorem pr8443 : Nat.Prime 8443 := by norm_num
theorem pr84431 : Nat.Prime 84431 := 
  lucas 7 [2, 5, 8443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr8443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr20959 : Nat.Prime 20959 := 
  lucas 7 [2, 3, 7, 499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr377263 : Nat.Prime 377263 := 
  lucas 5 [2, 3, 3, 20959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr20959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62625659 : Nat.Prime 62625659 := 
  lucas 2 [2, 83, 377263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr377263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item39799366382123539 : PrimeCert.Good 11 39799366382123539 :=
  fun _ => ⟨8, by decide, by decide, success [3, 13, 193, 84431, 62625659] ⟨pr3, pr13, pr193, pr84431, pr62625659, trivial⟩ (by decide +kernel)⟩
theorem item39824049838936183 : PrimeCert.Good 11 39824049838936183 :=
  composite 285071 (by decide +kernel)
theorem item39834138775634179 : PrimeCert.Good 11 39834138775634179 :=
  composite 313 (by decide +kernel)
theorem item39835499410683439 : PrimeCert.Good 11 39835499410683439 :=
  composite 74071 (by decide +kernel)
theorem item39859871911913923 : PrimeCert.Good 11 39859871911913923 :=
  composite 17669 (by decide +kernel)
theorem item39924278432283823 : PrimeCert.Good 11 39924278432283823 :=
  composite 43 (by decide +kernel)
theorem item39937929777920059 : PrimeCert.Good 11 39937929777920059 :=
  composite 29 (by decide +kernel)
theorem item40061795734446523 : PrimeCert.Good 11 40061795734446523 :=
  composite 23 (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr7417 : Nat.Prime 7417 := by norm_num
theorem pr14908171 : Nat.Prime 14908171 := 
  lucas 3 [2, 3, 5, 67, 7417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr67, pr7417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr6701 : Nat.Prime 6701 := by norm_num
theorem pr92674831 : Nat.Prime 92674831 := 
  lucas 3 [2, 3, 5, 461, 6701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr461, pr6701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40066754610378931 : PrimeCert.Good 11 40066754610378931 :=
  fun _ => ⟨1, by decide, by decide, success [29, 14908171, 92674831] ⟨pr29, pr14908171, pr92674831, trivial⟩ (by decide +kernel)⟩
theorem item40078429519565131 : PrimeCert.Good 11 40078429519565131 :=
  composite 29907299 (by decide +kernel)
theorem item40080876745821739 : PrimeCert.Good 11 40080876745821739 :=
  composite 331 (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr32109559159 : Nat.Prime 32109559159 := 
  lucas 3 [2, 3, 643, 859, 9689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr643, pr859, pr9689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25623428208883 : Nat.Prime 25623428208883 := 
  lucas 3 [2, 3, 7, 19, 32109559159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr32109559159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40100665146901927 : PrimeCert.Good 11 40100665146901927 :=
  fun _ => ⟨5, by decide, by decide, success [5, 313, 25623428208883] ⟨pr5, pr313, pr25623428208883, trivial⟩ (by decide +kernel)⟩
theorem item40156776065088223 : PrimeCert.Good 11 40156776065088223 :=
  composite 89 (by decide +kernel)
theorem item40217977358671039 : PrimeCert.Good 11 40217977358671039 :=
  composite 2239 (by decide +kernel)
theorem item40375193263764703 : PrimeCert.Good 11 40375193263764703 :=
  composite 67 (by decide +kernel)
theorem item40379493075559387 : PrimeCert.Good 11 40379493075559387 :=
  composite 22871 (by decide +kernel)
theorem item40517814150171079 : PrimeCert.Good 11 40517814150171079 :=
  composite 157 (by decide +kernel)
theorem item40543911869068087 : PrimeCert.Good 11 40543911869068087 :=
  composite 251 (by decide +kernel)
theorem item40553381956747003 : PrimeCert.Good 11 40553381956747003 :=
  composite 59 (by decide +kernel)
theorem pr6569 : Nat.Prime 6569 := by norm_num
theorem pr1379491 : Nat.Prime 1379491 := 
  lucas 7 [2, 3, 5, 7, 6569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr6569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr7027 : Nat.Prime 7027 := by norm_num
theorem pr28109 : Nat.Prime 28109 := 
  lucas 2 [2, 2, 7027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr329907165311653 : Nat.Prime 329907165311653 := 
  lucas 2 [2, 2, 3, 709, 28109, 1379491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr709, pr28109, pr1379491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item40578581333333383 : PrimeCert.Good 11 40578581333333383 :=
  fun _ => ⟨6, by decide, by decide, success [3, 41, 329907165311653] ⟨pr3, pr41, pr329907165311653, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [37365279677581507, 37372029033403303, 37387030926401503, 37411065492849115, 37418323319352403, 37459833078909931, 37484535148758079, 37532553283638151, 37591868225042539, 37603228141577779, 37626054622939087, 37744241422128739, 37752426205809631, 37771739193350131, 37775731686309079, 37782171728913679, 37869252245291923, 37984844073428683, 38041643844629251, 38076762296047903, 38083217952494527, 38089317116538907, 38132105935587631, 38137585172154631, 38153940269026723, 38174196985290907, 38273449217709787, 38380906015894807, 38463752486240827, 38523696307992079, 38556148870668823, 38649310638217927, 38656394068110739, 38698196576143903, 38808970461693979, 38958918208059427, 38978996620060051, 38979840493803031, 39028027589332387, 39041072931577651, 39060105256566727, 39100045441141339, 39274018104500251, 39345175177043803, 39409906034898079, 39431397211492183, 39447948364401823, 39543698940086779, 39560819467341103, 39590904608493487, 39592836646191187, 39629698101076903, 39631273479490723, 39687598292049187, 39781266457710751, 39799366382123539, 39824049838936183, 39834138775634179, 39835499410683439, 39859871911913923, 39924278432283823, 39937929777920059, 40061795734446523, 40066754610378931, 40078429519565131, 40080876745821739, 40100665146901927, 40156776065088223, 40217977358671039, 40375193263764703, 40379493075559387, 40517814150171079, 40543911869068087, 40553381956747003, 40578581333333383]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item37365279677581507 (
  cons item37372029033403303 (
  cons item37387030926401503 (
  cons item37411065492849115 (
  cons item37418323319352403 (
  cons item37459833078909931 (
  cons item37484535148758079 (
  cons item37532553283638151 (
  cons item37591868225042539 (
  cons item37603228141577779 (
  cons item37626054622939087 (
  cons item37744241422128739 (
  cons item37752426205809631 (
  cons item37771739193350131 (
  cons item37775731686309079 (
  cons item37782171728913679 (
  cons item37869252245291923 (
  cons item37984844073428683 (
  cons item38041643844629251 (
  cons item38076762296047903 (
  cons item38083217952494527 (
  cons item38089317116538907 (
  cons item38132105935587631 (
  cons item38137585172154631 (
  cons item38153940269026723 (
  cons item38174196985290907 (
  cons item38273449217709787 (
  cons item38380906015894807 (
  cons item38463752486240827 (
  cons item38523696307992079 (
  cons item38556148870668823 (
  cons item38649310638217927 (
  cons item38656394068110739 (
  cons item38698196576143903 (
  cons item38808970461693979 (
  cons item38958918208059427 (
  cons item38978996620060051 (
  cons item38979840493803031 (
  cons item39028027589332387 (
  cons item39041072931577651 (
  cons item39060105256566727 (
  cons item39100045441141339 (
  cons item39274018104500251 (
  cons item39345175177043803 (
  cons item39409906034898079 (
  cons item39431397211492183 (
  cons item39447948364401823 (
  cons item39543698940086779 (
  cons item39560819467341103 (
  cons item39590904608493487 (
  cons item39592836646191187 (
  cons item39629698101076903 (
  cons item39631273479490723 (
  cons item39687598292049187 (
  cons item39781266457710751 (
  cons item39799366382123539 (
  cons item39824049838936183 (
  cons item39834138775634179 (
  cons item39835499410683439 (
  cons item39859871911913923 (
  cons item39924278432283823 (
  cons item39937929777920059 (
  cons item40061795734446523 (
  cons item40066754610378931 (
  cons item40078429519565131 (
  cons item40080876745821739 (
  cons item40100665146901927 (
  cons item40156776065088223 (
  cons item40217977358671039 (
  cons item40375193263764703 (
  cons item40379493075559387 (
  cons item40517814150171079 (
  cons item40543911869068087 (
  cons item40553381956747003 (
  cons item40578581333333383 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b12
