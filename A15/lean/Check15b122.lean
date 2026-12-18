import Extra
namespace Sieve.Check15b122
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr33301 : Nat.Prime 33301 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr17317 : Nat.Prime 17317 := 
  lucas 2 [2, 2, 3, 3, 13, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr13, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103903 : Nat.Prime 103903 := 
  lucas 3 [2, 3, 17317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1662449 : Nat.Prime 1662449 := 
  lucas 3 [2, 2, 2, 2, 103903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr103903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr20753 : Nat.Prime 20753 := 
  lucas 3 [2, 2, 2, 2, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41507 : Nat.Prime 41507 := 
  lucas 2 [2, 20753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr276013082573 : Nat.Prime 276013082573 := 
  lucas 2 [2, 2, 41507, 1662449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41507, pr1662449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2012941054145208779 : Extra.Classified 2012941054145208779 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [3, 73, 33301, 276013082573] ⟨pr3, pr73, pr33301, pr276013082573, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr674263 : Nat.Prime 674263 := 
  lucas 3 [2, 3, 3, 47, 797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr2003 : Nat.Prime 2003 := by norm_num
theorem pr247414567 : Nat.Prime 247414567 := 
  lucas 5 [2, 3, 7, 17, 173, 2003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr17, pr173, pr2003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr989658269 : Nat.Prime 989658269 := 
  lucas 2 [2, 2, 247414567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr247414567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2013213789500580083 : Extra.Classified 2013213789500580083 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 431, 674263, 989658269] ⟨pr7, pr431, pr674263, pr989658269, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr1354193 : Nat.Prime 1354193 := 
  lucas 3 [2, 2, 2, 2, 7, 107, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr107, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8363 : Nat.Prime 8363 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr277021 : Nat.Prime 277021 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1487338491967 : Nat.Prime 1487338491967 := 
  lucas 3 [2, 3, 107, 8363, 277021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr107, pr8363, pr277021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2014143374452275823 : Extra.Classified 2014143374452275823 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [1354193, 1487338491967] ⟨pr1354193, pr1487338491967, trivial⟩ (by decide +kernel)⟩
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr2699371 : Nat.Prime 2699371 := 
  lucas 2 [2, 3, 3, 5, 89, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr89, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26993711 : Nat.Prime 26993711 := 
  lucas 29 [2, 5, 2699371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2699371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr323924533 : Nat.Prime 323924533 := 
  lucas 2 [2, 2, 3, 26993711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr26993711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13604830387 : Nat.Prime 13604830387 := 
  lucas 2 [2, 3, 7, 323924533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr323924533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr54419321549 : Nat.Prime 54419321549 := 
  lucas 2 [2, 2, 13604830387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13604830387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11321 : Nat.Prime 11321 := 
  lucas 3 [2, 2, 2, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr671528441789289611 : Nat.Prime 671528441789289611 := 
  lucas 2 [2, 5, 109, 11321, 54419321549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr109, pr11321, pr54419321549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2014585325367868849 : Extra.Classified 2014585325367868849 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 671528441789289611] ⟨pr3, pr671528441789289611, trivial⟩ (by decide +kernel)⟩
theorem pr3911 : Nat.Prime 3911 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1387807 : Nat.Prime 1387807 := 
  lucas 5 [2, 3, 7, 173, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr173, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr397157056033 : Nat.Prime 397157056033 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 11, 271, 1387807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr271, pr1387807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2014605776250154903 : Extra.Classified 2014605776250154903 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [1297, 3911, 397157056033] ⟨pr1297, pr3911, pr397157056033, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr36672161 : Nat.Prime 36672161 := 
  lucas 6 [2, 2, 2, 2, 2, 5, 7, 137, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr137, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7121 : Nat.Prime 7121 := by norm_num
theorem pr2705981 : Nat.Prime 2705981 := 
  lucas 3 [2, 2, 5, 19, 7121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr19, pr7121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18314079409 : Nat.Prime 18314079409 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 47, 2705981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr47, pr2705981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2014850605960899571 : Extra.Classified 2014850605960899571 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 36672161, 18314079409] ⟨pr3, pr36672161, pr18314079409, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr3901127 : Nat.Prime 3901127 := 
  lucas 5 [2, 17, 179, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr179, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr28813 : Nat.Prime 28813 := 
  lucas 2 [2, 2, 3, 7, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2938927 : Nat.Prime 2938927 := 
  lucas 3 [2, 3, 17, 28813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr28813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12020211431 : Nat.Prime 12020211431 := 
  lucas 7 [2, 5, 409, 2938927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr409, pr2938927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2016371968444861787 : Extra.Classified 2016371968444861787 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [43, 3901127, 12020211431] ⟨pr43, pr3901127, pr12020211431, trivial⟩ (by decide +kernel)⟩
theorem pr2437 : Nat.Prime 2437 := by norm_num
theorem pr456193 : Nat.Prime 456193 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr20107 : Nat.Prime 20107 := 
  lucas 2 [2, 3, 3, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7517 : Nat.Prime 7517 := by norm_num
theorem pr302288639 : Nat.Prime 302288639 := 
  lucas 7 [2, 7517, 20107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7517, pr20107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr604577279 : Nat.Prime 604577279 := 
  lucas 11 [2, 302288639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr302288639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2016402478412610433 : Extra.Classified 2016402478412610433 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 2437, 456193, 604577279] ⟨pr3, pr2437, pr456193, pr604577279, trivial⟩ (by decide +kernel)⟩
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr4153 : Nat.Prime 4153 := by norm_num
theorem pr1744261 : Nat.Prime 1744261 := 
  lucas 10 [2, 2, 3, 5, 7, 4153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr4153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17442611 : Nat.Prime 17442611 := 
  lucas 2 [2, 5, 1744261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1744261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34885223 : Nat.Prime 34885223 := 
  lucas 5 [2, 17442611] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17442611, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr320143 : Nat.Prime 320143 := 
  lucas 3 [2, 3, 229, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr229, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61467457 : Nat.Prime 61467457 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 3, 320143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr320143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2017791893951324507 : Extra.Classified 2017791893951324507 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [941, 34885223, 61467457] ⟨pr941, pr34885223, pr61467457, trivial⟩ (by decide +kernel)⟩
theorem pr1543 : Nat.Prime 1543 := by norm_num
theorem pr3471751 : Nat.Prime 3471751 := 
  lucas 12 [2, 3, 3, 5, 5, 5, 1543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr5, pr1543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr124979 : Nat.Prime 124979 := 
  lucas 2 [2, 7, 79, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr79, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1931925383 : Nat.Prime 1931925383 := 
  lucas 5 [2, 59, 131, 124979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr131, pr124979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2018856327987045541 : Extra.Classified 2018856327987045541 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 43, 3471751, 1931925383] ⟨pr7, pr43, pr3471751, pr1931925383, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr5431 : Nat.Prime 5431 := by norm_num
theorem pr325861 : Nat.Prime 325861 := 
  lucas 2 [2, 2, 3, 5, 5431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24765437 : Nat.Prime 24765437 := 
  lucas 2 [2, 2, 19, 325861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr325861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr39679 : Nat.Prime 39679 := 
  lucas 6 [2, 3, 17, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37377619 : Nat.Prime 37377619 := 
  lucas 2 [2, 3, 157, 39679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr157, pr39679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2018892962517373091 : Extra.Classified 2018892962517373091 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 727, 24765437, 37377619] ⟨pr3, pr727, pr24765437, pr37377619, trivial⟩ (by decide +kernel)⟩
theorem pr43597 : Nat.Prime 43597 := 
  lucas 2 [2, 2, 3, 3, 7, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174389 : Nat.Prime 174389 := 
  lucas 2 [2, 2, 43597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7673117 : Nat.Prime 7673117 := 
  lucas 2 [2, 2, 11, 174389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr174389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8867 : Nat.Prime 8867 := by norm_num
theorem pr103016807 : Nat.Prime 103016807 := 
  lucas 5 [2, 37, 157, 8867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr157, pr8867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2019625333412806057 : Extra.Classified 2019625333412806057 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 7, 73, 7673117, 103016807] ⟨pr5, pr7, pr73, pr7673117, pr103016807, trivial⟩ (by decide +kernel)⟩
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr54037 : Nat.Prime 54037 := 
  lucas 2 [2, 2, 3, 3, 19, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3242221 : Nat.Prime 3242221 := 
  lucas 10 [2, 2, 3, 5, 54037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr54037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7283 : Nat.Prime 7283 := by norm_num
theorem pr3452143 : Nat.Prime 3452143 := 
  lucas 3 [2, 3, 79, 7283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr79, pr7283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2019941614887983077 : Extra.Classified 2019941614887983077 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 43, 1399, 3242221, 3452143] ⟨pr3, pr43, pr1399, pr3242221, pr3452143, trivial⟩ (by decide +kernel)⟩
theorem pr4871 : Nat.Prime 4871 := by norm_num
theorem pr77659 : Nat.Prime 77659 := 
  lucas 2 [2, 3, 7, 43, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr43, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr147977 : Nat.Prime 147977 := 
  lucas 3 [2, 2, 2, 53, 349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr53, pr349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27819677 : Nat.Prime 27819677 := 
  lucas 2 [2, 2, 47, 147977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr147977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr222557417 : Nat.Prime 222557417 := 
  lucas 3 [2, 2, 2, 27819677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr27819677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1780459337 : Nat.Prime 1780459337 := 
  lucas 3 [2, 2, 2, 222557417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr222557417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2020520391111889391 : Extra.Classified 2020520391111889391 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 4871, 77659, 1780459337] ⟨pr3, pr4871, pr77659, pr1780459337, trivial⟩ (by decide +kernel)⟩
theorem pr4451 : Nat.Prime 4451 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr80929 : Nat.Prime 80929 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 3, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr323717 : Nat.Prime 323717 := 
  lucas 2 [2, 2, 80929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr80929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr335473 : Nat.Prime 335473 := 
  lucas 5 [2, 2, 2, 2, 3, 29, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr29, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118909288580485387 : Nat.Prime 118909288580485387 := 
  lucas 2 [2, 3, 41, 4451, 323717, 335473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr4451, pr323717, pr335473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2021457905868252091 : Extra.Classified 2021457905868252091 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 118909288580485387] ⟨pr17, pr118909288580485387, trivial⟩ (by decide +kernel)⟩
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr147966431 : Nat.Prime 147966431 := 
  lucas 13 [2, 5, 127, 263, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr127, pr263, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr288782236255494001 : Nat.Prime 288782236255494001 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 5, 5, 239, 1361, 147966431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr239, pr1361, pr147966431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2021475653788458071 : Extra.Classified 2021475653788458071 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 288782236255494001] ⟨pr7, pr288782236255494001, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr60661 : Nat.Prime 60661 := 
  lucas 2 [2, 2, 3, 3, 5, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr806791301 : Nat.Prime 806791301 := 
  lucas 2 [2, 2, 5, 5, 7, 19, 60661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr19, pr60661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2021831622555912337 : Extra.Classified 2021831622555912337 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 17, 71, 137, 433, 806791301] ⟨pr5, pr7, pr17, pr71, pr137, pr433, pr806791301, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr23557 : Nat.Prime 23557 := 
  lucas 5 [2, 2, 3, 13, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr129083 : Nat.Prime 129083 := 
  lucas 2 [2, 233, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2029 : Nat.Prime 2029 := by norm_num
theorem pr4714369327 : Nat.Prime 4714369327 := 
  lucas 3 [2, 3, 3, 2029, 129083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2029, pr129083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2022225955481855083 : Extra.Classified 2022225955481855083 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [131, 139, 23557, 4714369327] ⟨pr131, pr139, pr23557, pr4714369327, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr48991 : Nat.Prime 48991 := 
  lucas 6 [2, 3, 5, 23, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr23, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9749 : Nat.Prime 9749 := by norm_num
theorem pr1052893 : Nat.Prime 1052893 := 
  lucas 2 [2, 2, 3, 3, 3, 9749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr9749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr326741 : Nat.Prime 326741 := 
  lucas 2 [2, 2, 5, 17, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1960447 : Nat.Prime 1960447 := 
  lucas 6 [2, 3, 326741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr326741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7841789 : Nat.Prime 7841789 := 
  lucas 2 [2, 2, 1960447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1960447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2022486817252814291 : Extra.Classified 2022486817252814291 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 48991, 1052893, 7841789] ⟨pr5, pr48991, pr1052893, pr7841789, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr838837 : Nat.Prime 838837 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 3, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8388371 : Nat.Prime 8388371 := 
  lucas 2 [2, 5, 838837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr838837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3005339056751177 : Nat.Prime 3005339056751177 := 
  lucas 3 [2, 2, 2, 17, 17, 241, 643, 8388371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr17, pr241, pr643, pr8388371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2022593185193542123 : Extra.Classified 2022593185193542123 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [673, 3005339056751177] ⟨pr673, pr3005339056751177, trivial⟩ (by decide +kernel)⟩
theorem pr4013 : Nat.Prime 4013 := by norm_num
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr778081 : Nat.Prime 778081 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8011 : Nat.Prime 8011 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr647769461 : Nat.Prime 647769461 := 
  lucas 2 [2, 2, 5, 13, 311, 8011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr311, pr8011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2022620662367160437 : Extra.Classified 2022620662367160437 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [4013, 778081, 647769461] ⟨pr4013, pr778081, pr647769461, trivial⟩ (by decide +kernel)⟩
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr1143143 : Nat.Prime 1143143 := 
  lucas 5 [2, 7, 11, 13, 571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr13, pr571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr844427 : Nat.Prime 844427 := 
  lucas 2 [2, 11, 131, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr131, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6755417 : Nat.Prime 6755417 := 
  lucas 3 [2, 2, 2, 844427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr844427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr674305191674387659 : Nat.Prime 674305191674387659 := 
  lucas 2 [2, 3, 3, 3, 3, 7, 7, 11, 1143143, 6755417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr7, pr11, pr1143143, pr6755417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2022915575023167073 : Extra.Classified 2022915575023167073 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 674305191674387659] ⟨pr3, pr674305191674387659, trivial⟩ (by decide +kernel)⟩
theorem pr8581 : Nat.Prime 8581 := by norm_num
theorem pr79700329 : Nat.Prime 79700329 := 
  lucas 26 [2, 2, 2, 3, 3, 3, 43, 8581] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr43, pr8581, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66310673729 : Nat.Prime 66310673729 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 79700329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr79700329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34348928991623 : Nat.Prime 34348928991623 := 
  lucas 7 [2, 7, 37, 66310673729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr37, pr66310673729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68697857983247 : Nat.Prime 68697857983247 := 
  lucas 5 [2, 34348928991623] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr34348928991623, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2023151917606624151 : Nat.Prime 2023151917606624151 := 
  lucas 7 [2, 5, 5, 19, 31, 68697857983247] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr19, pr31, pr68697857983247, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2023151917606624183 : Extra.Classified 2023151917606624183 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2023151917606624151] ⟨pr2023151917606624151, trivial⟩ (by decide +kernel)⟩
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr11032927 : Nat.Prime 11032927 := 
  lucas 3 [2, 3, 1021, 1801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1021, pr1801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr20219 : Nat.Prime 20219 := 
  lucas 2 [2, 11, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr404381 : Nat.Prime 404381 := 
  lucas 3 [2, 2, 5, 20219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr20219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2583994591 : Nat.Prime 2583994591 := 
  lucas 3 [2, 3, 3, 5, 71, 404381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr71, pr404381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2024140682053756039 : Extra.Classified 2024140682053756039 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [71, 11032927, 2583994591] ⟨pr71, pr11032927, pr2583994591, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2012941054145208779, 2013213789500580083, 2014143374452275823, 2014585325367868849, 2014605776250154903, 2014850605960899571, 2016371968444861787, 2016402478412610433, 2017791893951324507, 2018856327987045541, 2018892962517373091, 2019625333412806057, 2019941614887983077, 2020520391111889391, 2021457905868252091, 2021475653788458071, 2021831622555912337, 2022225955481855083, 2022486817252814291, 2022593185193542123, 2022620662367160437, 2022915575023167073, 2023151917606624183, 2024140682053756039]
theorem checked : Safe Extra.Classified entries :=
  cons item2012941054145208779 (
  cons item2013213789500580083 (
  cons item2014143374452275823 (
  cons item2014585325367868849 (
  cons item2014605776250154903 (
  cons item2014850605960899571 (
  cons item2016371968444861787 (
  cons item2016402478412610433 (
  cons item2017791893951324507 (
  cons item2018856327987045541 (
  cons item2018892962517373091 (
  cons item2019625333412806057 (
  cons item2019941614887983077 (
  cons item2020520391111889391 (
  cons item2021457905868252091 (
  cons item2021475653788458071 (
  cons item2021831622555912337 (
  cons item2022225955481855083 (
  cons item2022486817252814291 (
  cons item2022593185193542123 (
  cons item2022620662367160437 (
  cons item2022915575023167073 (
  cons item2023151917606624183 (
  cons item2024140682053756039 (nil))))))))))))))))))))))))
end Sieve.Check15b122
