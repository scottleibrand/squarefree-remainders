import Extra
namespace Sieve.Check15b87
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr10077071 : Nat.Prime 10077071 := 
  lucas 7 [2, 5, 631, 1597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr631, pr1597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1456136759501 : Nat.Prime 1456136759501 := 
  lucas 2 [2, 2, 5, 5, 5, 17, 17, 10077071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr17, pr17, pr10077071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr113578667241079 : Nat.Prime 113578667241079 := 
  lucas 3 [2, 3, 13, 1456136759501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1456136759501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1488675591528826549 : Extra.Classified 1488675591528826549 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 257, 113578667241079] ⟨pr3, pr17, pr257, pr113578667241079, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr149029561 : Nat.Prime 149029561 := 
  lucas 11 [2, 2, 2, 3, 3, 5, 347, 1193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr347, pr1193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104618751823 : Nat.Prime 104618751823 := 
  lucas 3 [2, 3, 3, 3, 13, 149029561] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr149029561, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr627712510939 : Nat.Prime 627712510939 := 
  lucas 2 [2, 3, 104618751823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr104618751823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13809675240659 : Nat.Prime 13809675240659 := 
  lucas 2 [2, 11, 627712510939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr627712510939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr4170521922679019 : Nat.Prime 4170521922679019 := 
  lucas 2 [2, 151, 13809675240659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr151, pr13809675240659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1488876326396409791 : Extra.Classified 1488876326396409791 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 17, 4170521922679019] ⟨pr3, pr7, pr17, pr4170521922679019, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr56519 : Nat.Prime 56519 := 
  lucas 13 [2, 7, 11, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr13367 : Nat.Prime 13367 := 
  lucas 5 [2, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr117282059 : Nat.Prime 117282059 := 
  lucas 2 [2, 41, 107, 13367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr107, pr13367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1490687259400081777 : Extra.Classified 1490687259400081777 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 41, 1097, 56519, 117282059] ⟨pr5, pr41, pr1097, pr56519, pr117282059, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr4967 : Nat.Prime 4967 := by norm_num
theorem pr29803 : Nat.Prime 29803 := 
  lucas 7 [2, 3, 4967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr34781 : Nat.Prime 34781 := 
  lucas 2 [2, 2, 5, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr41081 : Nat.Prime 41081 := 
  lucas 3 [2, 2, 2, 5, 13, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1490896754574027509 : Extra.Classified 1490896754574027509 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [157, 223, 29803, 34781, 41081] ⟨pr157, pr223, pr29803, pr34781, pr41081, trivial⟩ (by decide +kernel)⟩
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr6547 : Nat.Prime 6547 := by norm_num
theorem pr5113 : Nat.Prime 5113 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr56928143 : Nat.Prime 56928143 := 
  lucas 5 [2, 19, 293, 5113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr293, pr5113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113856287 : Nat.Prime 113856287 := 
  lucas 5 [2, 56928143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56928143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1225465730465917 : Nat.Prime 1225465730465917 := 
  lucas 2 [2, 2, 3, 137, 6547, 113856287] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr137, pr6547, pr113856287, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1491391793977021021 : Extra.Classified 1491391793977021021 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1217, 1225465730465917] ⟨pr1217, pr1225465730465917, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr10223 : Nat.Prime 10223 := 
  lucas 5 [2, 19, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8587321 : Nat.Prime 8587321 := 
  lucas 11 [2, 2, 2, 3, 5, 7, 10223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr10223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr167809 : Nat.Prime 167809 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 3, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1678091 : Nat.Prime 1678091 := 
  lucas 2 [2, 5, 167809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr167809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr24818965891 : Nat.Prime 24818965891 := 
  lucas 10 [2, 3, 5, 17, 29, 1678091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr29, pr1678091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1491898988958476141 : Extra.Classified 1491898988958476141 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 8587321, 24818965891] ⟨pr7, pr8587321, pr24818965891, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr154087 : Nat.Prime 154087 := 
  lucas 5 [2, 3, 61, 421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19414963 : Nat.Prime 19414963 := 
  lucas 2 [2, 3, 3, 7, 154087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr154087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr14321952245989 : Nat.Prime 14321952245989 := 
  lucas 7 [2, 2, 3, 3, 31, 661, 19414963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr661, pr19414963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1493306994832535191 : Extra.Classified 1493306994832535191 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [127, 821, 14321952245989] ⟨pr127, pr821, pr14321952245989, trivial⟩ (by decide +kernel)⟩
theorem pr7253 : Nat.Prime 7253 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr23917 : Nat.Prime 23917 := 
  lucas 2 [2, 2, 3, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr132499 : Nat.Prime 132499 := 
  lucas 2 [2, 3, 3, 17, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr205901214451843 : Nat.Prime 205901214451843 := 
  lucas 2 [2, 3, 7, 7, 13, 17, 23917, 132499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr13, pr17, pr23917, pr132499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1493401508419217287 : Extra.Classified 1493401508419217287 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7253, 205901214451843] ⟨pr7253, pr205901214451843, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr72103 : Nat.Prime 72103 := 
  lucas 6 [2, 3, 61, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr98899 : Nat.Prime 98899 := 
  lucas 2 [2, 3, 53, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr395597 : Nat.Prime 395597 := 
  lucas 2 [2, 2, 98899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr98899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr52374793 : Nat.Prime 52374793 := 
  lucas 5 [2, 2, 2, 3, 19, 331, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr331, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1493924480053913371 : Extra.Classified 1493924480053913371 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [72103, 395597, 52374793] ⟨pr72103, pr395597, pr52374793, trivial⟩ (by decide +kernel)⟩
theorem pr8123 : Nat.Prime 8123 := by norm_num
theorem pr4871 : Nat.Prime 4871 := by norm_num
theorem pr158268533 : Nat.Prime 158268533 := 
  lucas 2 [2, 2, 4871, 8123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4871, pr8123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr104903093 : Nat.Prime 104903093 := 
  lucas 2 [2, 2, 7, 23, 29, 41, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr23, pr29, pr41, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3147092791 : Nat.Prime 3147092791 := 
  lucas 3 [2, 3, 5, 104903093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr104903093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1494257277739337833 : Extra.Classified 1494257277739337833 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 158268533, 3147092791] ⟨pr3, pr158268533, pr3147092791, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr262133 : Nat.Prime 262133 := 
  lucas 2 [2, 2, 13, 71, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr71, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr20347 : Nat.Prime 20347 := 
  lucas 3 [2, 3, 3391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr488329 : Nat.Prime 488329 := 
  lucas 11 [2, 2, 2, 3, 20347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr20347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55669507 : Nat.Prime 55669507 := 
  lucas 3 [2, 3, 19, 488329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr488329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1495106848369648361 : Extra.Classified 1495106848369648361 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 31, 661, 262133, 55669507] ⟨pr5, pr31, pr661, pr262133, pr55669507, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr12671 : Nat.Prime 12671 := 
  lucas 14 [2, 5, 7, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2154071 : Nat.Prime 2154071 := 
  lucas 23 [2, 5, 17, 12671] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr12671, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17232569 : Nat.Prime 17232569 := 
  lucas 3 [2, 2, 2, 2154071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2154071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9833 : Nat.Prime 9833 := by norm_num
theorem pr255659 : Nat.Prime 255659 := 
  lucas 2 [2, 13, 9833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr9833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr387698199501449 : Nat.Prime 387698199501449 := 
  lucas 3 [2, 2, 2, 11, 255659, 17232569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr255659, pr17232569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1496127351876092203 : Extra.Classified 1496127351876092203 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 227, 387698199501449] ⟨pr17, pr227, pr387698199501449, trivial⟩ (by decide +kernel)⟩
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr53093 : Nat.Prime 53093 := 
  lucas 2 [2, 2, 13, 1021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106187 : Nat.Prime 106187 := 
  lucas 2 [2, 53093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr16127 : Nat.Prime 16127 := 
  lucas 5 [2, 11, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96763 : Nat.Prime 96763 := 
  lucas 5 [2, 3, 16127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr16127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr22717 : Nat.Prime 22717 := 
  lucas 2 [2, 2, 3, 3, 631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2013519205037 : Nat.Prime 2013519205037 := 
  lucas 2 [2, 2, 229, 22717, 96763] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr229, pr22717, pr96763, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1496666946776847437 : Extra.Classified 1496666946776847437 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 106187, 2013519205037] ⟨pr7, pr106187, pr2013519205037, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr7159 : Nat.Prime 7159 := by norm_num
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr65447 : Nat.Prime 65447 := 
  lucas 5 [2, 43, 761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3779 : Nat.Prime 3779 := by norm_num
theorem pr393017 : Nat.Prime 393017 := 
  lucas 5 [2, 2, 2, 13, 3779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr3779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5502239 : Nat.Prime 5502239 := 
  lucas 7 [2, 7, 393017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr393017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1497813323838035899 : Extra.Classified 1497813323838035899 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 83, 7159, 65447, 5502239] ⟨pr7, pr83, pr7159, pr65447, pr5502239, trivial⟩ (by decide +kernel)⟩
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr3623881 : Nat.Prime 3623881 := 
  lucas 11 [2, 2, 2, 3, 5, 13, 23, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr13, pr23, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9677 : Nat.Prime 9677 := by norm_num
theorem pr7896433 : Nat.Prime 7896433 := 
  lucas 10 [2, 2, 2, 2, 3, 17, 9677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr9677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1498977968793405671 : Extra.Classified 1498977968793405671 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 19, 919, 3623881, 7896433] ⟨pr3, pr19, pr919, pr3623881, pr7896433, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr1280101 : Nat.Prime 1280101 := 
  lucas 19 [2, 2, 3, 5, 5, 17, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr17, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8179 : Nat.Prime 8179 := by norm_num
theorem pr32717 : Nat.Prime 32717 := 
  lucas 2 [2, 2, 8179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr28725527 : Nat.Prime 28725527 := 
  lucas 5 [2, 439, 32717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr439, pr32717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1499066832197000621 : Extra.Classified 1499066832197000621 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 107, 127, 1280101, 28725527] ⟨pr3, pr107, pr127, pr1280101, pr28725527, trivial⟩ (by decide +kernel)⟩
theorem pr487 : Nat.Prime 487 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr78877 : Nat.Prime 78877 := 
  lucas 2 [2, 2, 3, 3, 7, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2366311 : Nat.Prime 2366311 := 
  lucas 6 [2, 3, 5, 78877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr78877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr991 : Nat.Prime 991 := by norm_num
theorem pr27749 : Nat.Prime 27749 := 
  lucas 3 [2, 2, 7, 991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7991713 : Nat.Prime 7991713 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 27749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr27749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1501164436741761107 : Extra.Classified 1501164436741761107 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [163, 487, 2366311, 7991713] ⟨pr163, pr487, pr2366311, pr7991713, trivial⟩ (by decide +kernel)⟩
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr15791 : Nat.Prime 15791 := 
  lucas 29 [2, 5, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31583 : Nat.Prime 31583 := 
  lucas 5 [2, 15791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13331 : Nat.Prime 13331 := 
  lucas 2 [2, 5, 31, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106649 : Nat.Prime 106649 := 
  lucas 3 [2, 2, 2, 13331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr493583 : Nat.Prime 493583 := 
  lucas 5 [2, 19, 31, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1501267598913355807 : Extra.Classified 1501267598913355807 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 43, 31583, 106649, 493583] ⟨pr3, pr7, pr43, pr31583, pr106649, pr493583, trivial⟩ (by decide +kernel)⟩
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr12959 : Nat.Prime 12959 := 
  lucas 7 [2, 11, 19, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr19, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr553064203 : Nat.Prime 553064203 := 
  lucas 2 [2, 3, 3, 2371, 12959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2371, pr12959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40751 : Nat.Prime 40751 := 
  lucas 14 [2, 5, 5, 5, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811365096112309 : Nat.Prime 811365096112309 := 
  lucas 2 [2, 2, 3, 3, 40751, 553064203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr40751, pr553064203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1501836792903883991 : Extra.Classified 1501836792903883991 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 617, 811365096112309] ⟨pr3, pr617, pr811365096112309, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr69499 : Nat.Prime 69499 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr23909 : Nat.Prime 23909 := 
  lucas 2 [2, 2, 43, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334727 : Nat.Prime 334727 := 
  lucas 5 [2, 7, 23909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr98680866871 : Nat.Prime 98680866871 := 
  lucas 6 [2, 3, 5, 31, 317, 334727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr317, pr334727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1501950523100210759 : Extra.Classified 1501950523100210759 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 73, 69499, 98680866871] ⟨pr3, pr73, pr69499, pr98680866871, trivial⟩ (by decide +kernel)⟩
theorem pr4339 : Nat.Prime 4339 := by norm_num
theorem pr3631 : Nat.Prime 3631 := by norm_num
theorem pr21787 : Nat.Prime 21787 := 
  lucas 23 [2, 3, 3631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr934463 : Nat.Prime 934463 := 
  lucas 5 [2, 659, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr659, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5300274137 : Nat.Prime 5300274137 := 
  lucas 3 [2, 2, 2, 709, 934463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr709, pr934463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1503165054331234939 : Extra.Classified 1503165054331234939 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 4339, 21787, 5300274137] ⟨pr3, pr4339, pr21787, pr5300274137, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr304411 : Nat.Prime 304411 := 
  lucas 2 [2, 3, 5, 73, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr73, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr145508459 : Nat.Prime 145508459 := 
  lucas 2 [2, 239, 304411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr304411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4931937045609337 : Nat.Prime 4931937045609337 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 7, 29, 773, 145508459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr29, pr773, pr145508459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1504240798910849833 : Extra.Classified 1504240798910849833 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 61, 4931937045609337] ⟨pr5, pr61, pr4931937045609337, trivial⟩ (by decide +kernel)⟩
theorem pr3557 : Nat.Prime 3557 := by norm_num
theorem pr4139 : Nat.Prime 4139 := by norm_num
theorem pr7069 : Nat.Prime 7069 := by norm_num
theorem pr18773 : Nat.Prime 18773 := 
  lucas 2 [2, 2, 13, 19, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr19, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2065031 : Nat.Prime 2065031 := 
  lucas 11 [2, 5, 11, 18773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr18773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1504395026142469771 : Extra.Classified 1504395026142469771 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 3557, 4139, 7069, 2065031] ⟨pr7, pr3557, pr4139, pr7069, pr2065031, trivial⟩ (by decide +kernel)⟩
theorem pr5521 : Nat.Prime 5521 := by norm_num
theorem pr15601 : Nat.Prime 15601 := 
  lucas 23 [2, 2, 2, 2, 3, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151717 : Nat.Prime 151717 := 
  lucas 2 [2, 2, 3, 47, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr47, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2730907 : Nat.Prime 2730907 := 
  lucas 3 [2, 3, 3, 151717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr151717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr272500813164373 : Nat.Prime 272500813164373 := 
  lucas 2 [2, 2, 3, 13, 41, 15601, 2730907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr41, pr15601, pr2730907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1504476989480507429 : Extra.Classified 1504476989480507429 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5521, 272500813164373] ⟨pr5521, pr272500813164373, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1488675591528826549, 1488876326396409791, 1490687259400081777, 1490896754574027509, 1491391793977021021, 1491898988958476141, 1493306994832535191, 1493401508419217287, 1493924480053913371, 1494257277739337833, 1495106848369648361, 1496127351876092203, 1496666946776847437, 1497813323838035899, 1498977968793405671, 1499066832197000621, 1501164436741761107, 1501267598913355807, 1501836792903883991, 1501950523100210759, 1503165054331234939, 1504240798910849833, 1504395026142469771, 1504476989480507429]
theorem checked : Safe Extra.Classified entries :=
  cons item1488675591528826549 (
  cons item1488876326396409791 (
  cons item1490687259400081777 (
  cons item1490896754574027509 (
  cons item1491391793977021021 (
  cons item1491898988958476141 (
  cons item1493306994832535191 (
  cons item1493401508419217287 (
  cons item1493924480053913371 (
  cons item1494257277739337833 (
  cons item1495106848369648361 (
  cons item1496127351876092203 (
  cons item1496666946776847437 (
  cons item1497813323838035899 (
  cons item1498977968793405671 (
  cons item1499066832197000621 (
  cons item1501164436741761107 (
  cons item1501267598913355807 (
  cons item1501836792903883991 (
  cons item1501950523100210759 (
  cons item1503165054331234939 (
  cons item1504240798910849833 (
  cons item1504395026142469771 (
  cons item1504476989480507429 (nil))))))))))))))))))))))))
end Sieve.Check15b87
