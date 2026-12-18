import Basic
namespace Sieve.Rem7b7
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem item23465120288774623 : PrimeCert.Good 11 23465120288774623 :=
  composite 2413007 (by decide +kernel)
theorem item23473533829990939 : PrimeCert.Good 11 23473533829990939 :=
  composite 131 (by decide +kernel)
theorem item23507433765943927 : PrimeCert.Good 11 23507433765943927 :=
  composite 16667659 (by decide +kernel)
theorem item23521423121911051 : PrimeCert.Good 11 23521423121911051 :=
  composite 71 (by decide +kernel)
theorem item23551431153704539 : PrimeCert.Good 11 23551431153704539 :=
  composite 683 (by decide +kernel)
theorem item23797539324389527 : PrimeCert.Good 11 23797539324389527 :=
  composite 73 (by decide +kernel)
theorem item23823591044620651 : PrimeCert.Good 11 23823591044620651 :=
  composite 3461 (by decide +kernel)
theorem item23849843608626631 : PrimeCert.Good 11 23849843608626631 :=
  composite 61 (by decide +kernel)
theorem item24116639249253751 : PrimeCert.Good 11 24116639249253751 :=
  composite 199 (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr2011 : Nat.Prime 2011 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr18371 : Nat.Prime 18371 := 
  lucas 11 [2, 5, 11, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr11372347099 : Nat.Prime 11372347099 := 
  lucas 7 [2, 3, 3, 7, 17, 17, 17, 18371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr17, pr17, pr17, pr18371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24127628466973903 : PrimeCert.Good 11 24127628466973903 :=
  fun _ => ⟨3, by decide, by decide, success [5, 211, 2011, 11372347099] ⟨pr5, pr211, pr2011, pr11372347099, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr231859 : Nat.Prime 231859 := 
  lucas 2 [2, 3, 3, 11, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6151 : Nat.Prime 6151 := by norm_num
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr418464833 : Nat.Prime 418464833 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1063, 6151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1063, pr6151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24159184590922207 : PrimeCert.Good 11 24159184590922207 :=
  fun _ => ⟨2, by decide, by decide, success [3, 83, 231859, 418464833] ⟨pr3, pr83, pr231859, pr418464833, trivial⟩ (by decide +kernel)⟩
theorem item24176417768042443 : PrimeCert.Good 11 24176417768042443 :=
  composite 23 (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr9883 : Nat.Prime 9883 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr23167 : Nat.Prime 23167 := 
  lucas 3 [2, 3, 3, 3, 3, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr350033 : Nat.Prime 350033 := 
  lucas 3 [2, 2, 2, 2, 131, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr131, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr700067 : Nat.Prime 700067 := 
  lucas 2 [2, 350033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr350033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24203331410566939 : PrimeCert.Good 11 24203331410566939 :=
  fun _ => ⟨1, by decide, by decide, success [151, 9883, 23167, 700067] ⟨pr151, pr9883, pr23167, pr700067, trivial⟩ (by decide +kernel)⟩
theorem item24214045254647623 : PrimeCert.Good 11 24214045254647623 :=
  composite 499 (by decide +kernel)
theorem item24241987562666983 : PrimeCert.Good 11 24241987562666983 :=
  composite 1618333 (by decide +kernel)
theorem item24269189930555551 : PrimeCert.Good 11 24269189930555551 :=
  composite 29 (by decide +kernel)
theorem item24288290340471187 : PrimeCert.Good 11 24288290340471187 :=
  composite 4723 (by decide +kernel)
theorem item24362453698636183 : PrimeCert.Good 11 24362453698636183 :=
  composite 13 (by decide +kernel)
theorem item24378128868871303 : PrimeCert.Good 11 24378128868871303 :=
  composite 10607 (by decide +kernel)
theorem item24414043562033623 : PrimeCert.Good 11 24414043562033623 :=
  composite 417721 (by decide +kernel)
theorem item24451004095295551 : PrimeCert.Good 11 24451004095295551 :=
  composite 619 (by decide +kernel)
theorem item24535027087050031 : PrimeCert.Good 11 24535027087050031 :=
  composite 491 (by decide +kernel)
theorem item24549389742251851 : PrimeCert.Good 11 24549389742251851 :=
  composite 10229203 (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr28697 : Nat.Prime 28697 := 
  lucas 3 [2, 2, 2, 17, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4706309 : Nat.Prime 4706309 := 
  lucas 2 [2, 2, 41, 28697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr28697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr11777 : Nat.Prime 11777 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70663 : Nat.Prime 70663 := 
  lucas 3 [2, 3, 11777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr8228911971981049 : Nat.Prime 8228911971981049 := 
  lucas 7 [2, 2, 2, 3, 1031, 70663, 4706309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1031, pr70663, pr4706309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24686735915943151 : PrimeCert.Good 11 24686735915943151 :=
  fun _ => ⟨2, by decide, by decide, success [3, 8228911971981049] ⟨pr3, pr8228911971981049, trivial⟩ (by decide +kernel)⟩
theorem item24700759852657939 : PrimeCert.Good 11 24700759852657939 :=
  composite 610123 (by decide +kernel)
theorem item24703313699326903 : PrimeCert.Good 11 24703313699326903 :=
  composite 347 (by decide +kernel)
theorem item24704993591188639 : PrimeCert.Good 11 24704993591188639 :=
  composite 163 (by decide +kernel)
theorem item24728509799775079 : PrimeCert.Good 11 24728509799775079 :=
  composite 107 (by decide +kernel)
theorem item24756317532269107 : PrimeCert.Good 11 24756317532269107 :=
  composite 29 (by decide +kernel)
theorem item24775740951552403 : PrimeCert.Good 11 24775740951552403 :=
  composite 7213 (by decide +kernel)
theorem item24782596021908187 : PrimeCert.Good 11 24782596021908187 :=
  composite 31 (by decide +kernel)
theorem item24871058656517203 : PrimeCert.Good 11 24871058656517203 :=
  composite 13 (by decide +kernel)
theorem item24887163854295331 : PrimeCert.Good 11 24887163854295331 :=
  composite 53 (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1061040061 : Nat.Prime 1061040061 := 
  lucas 18 [2, 2, 3, 3, 3, 3, 3, 5, 233, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr3, pr5, pr233, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127324807321 : Nat.Prime 127324807321 := 
  lucas 7 [2, 2, 2, 3, 5, 1061040061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1061040061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item24962665099318783 : PrimeCert.Good 11 24962665099318783 :=
  fun _ => ⟨7, by decide, by decide, success [5, 113, 347, 127324807321] ⟨pr5, pr113, pr347, pr127324807321, trivial⟩ (by decide +kernel)⟩
theorem item25070257082844079 : PrimeCert.Good 11 25070257082844079 :=
  composite 2129 (by decide +kernel)
theorem item25158335823760507 : PrimeCert.Good 11 25158335823760507 :=
  composite 29 (by decide +kernel)
theorem item25194427160155387 : PrimeCert.Good 11 25194427160155387 :=
  composite 67131613 (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr38281 : Nat.Prime 38281 := 
  lucas 14 [2, 2, 2, 3, 5, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr31620107 : Nat.Prime 31620107 := 
  lucas 5 [2, 7, 59, 38281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr59, pr38281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr16553 : Nat.Prime 16553 := 
  lucas 3 [2, 2, 2, 2069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr159637133 : Nat.Prime 159637133 := 
  lucas 2 [2, 2, 2411, 16553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2411, pr16553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item25238716133166187 : PrimeCert.Good 11 25238716133166187 :=
  fun _ => ⟨5, by decide, by decide, success [5, 31620107, 159637133] ⟨pr5, pr31620107, pr159637133, trivial⟩ (by decide +kernel)⟩
theorem item25310152128619087 : PrimeCert.Good 11 25310152128619087 :=
  composite 17167 (by decide +kernel)
theorem item25324685506012939 : PrimeCert.Good 11 25324685506012939 :=
  composite 2713 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr14389 : Nat.Prime 14389 := 
  lucas 2 [2, 2, 3, 11, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1451 : Nat.Prime 1451 := by norm_num
theorem pr226357 : Nat.Prime 226357 := 
  lucas 2 [2, 2, 3, 13, 1451] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr1451, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1358143 : Nat.Prime 1358143 := 
  lucas 3 [2, 3, 226357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr226357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item25365950418165883 : PrimeCert.Good 11 25365950418165883 :=
  fun _ => ⟨8, by decide, by decide, success [3, 17, 31, 821, 14389, 1358143] ⟨pr3, pr17, pr31, pr821, pr14389, pr1358143, trivial⟩ (by decide +kernel)⟩
theorem item25371868973826607 : PrimeCert.Good 11 25371868973826607 :=
  composite 10369 (by decide +kernel)
theorem item25440883615236751 : PrimeCert.Good 11 25440883615236751 :=
  composite 6761 (by decide +kernel)
theorem item25794631724119927 : PrimeCert.Good 11 25794631724119927 :=
  composite 23 (by decide +kernel)
theorem item25937942252473987 : PrimeCert.Good 11 25937942252473987 :=
  composite 149 (by decide +kernel)
theorem item26002877672915431 : PrimeCert.Good 11 26002877672915431 :=
  composite 37 (by decide +kernel)
theorem item26010798242728219 : PrimeCert.Good 11 26010798242728219 :=
  composite 109 (by decide +kernel)
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr24877 : Nat.Prime 24877 := 
  lucas 5 [2, 2, 3, 3, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr355057 : Nat.Prime 355057 := 
  lucas 7 [2, 2, 2, 2, 3, 13, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr13, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3550571 : Nat.Prime 3550571 := 
  lucas 14 [2, 5, 355057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr355057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349489804673 : Nat.Prime 349489804673 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 769, 3550571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr769, pr3550571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26082773612550727 : PrimeCert.Good 11 26082773612550727 :=
  fun _ => ⟨6, by decide, by decide, success [3, 24877, 349489804673] ⟨pr3, pr24877, pr349489804673, trivial⟩ (by decide +kernel)⟩
theorem item26104910652076183 : PrimeCert.Good 11 26104910652076183 :=
  composite 2075197 (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2467 : Nat.Prime 2467 := by norm_num
theorem pr5003077 : Nat.Prime 5003077 := 
  lucas 5 [2, 2, 3, 13, 13, 2467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr13, pr2467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6994301647 : Nat.Prime 6994301647 := 
  lucas 5 [2, 3, 233, 5003077] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr233, pr5003077, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36636152026987 : Nat.Prime 36636152026987 := 
  lucas 2 [2, 3, 3, 3, 97, 6994301647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr97, pr6994301647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26121576395243779 : PrimeCert.Good 11 26121576395243779 :=
  fun _ => ⟨11, by decide, by decide, success [23, 31, 36636152026987] ⟨pr23, pr31, pr36636152026987, trivial⟩ (by decide +kernel)⟩
theorem item26176692161167027 : PrimeCert.Good 11 26176692161167027 :=
  composite 1307 (by decide +kernel)
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr3391 : Nat.Prime 3391 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr799982149 : Nat.Prime 799982149 := 
  lucas 2 [2, 2, 3, 7, 43, 241, 919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr43, pr241, pr919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26188786816918387 : PrimeCert.Good 11 26188786816918387 :=
  fun _ => ⟨0, by decide, by decide, success [2, 3, 1609, 3391, 799982149] ⟨pr2, pr3, pr1609, pr3391, pr799982149, trivial⟩ (by decide +kernel)⟩
theorem item26263429299979603 : PrimeCert.Good 11 26263429299979603 :=
  composite 43 (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2039 : Nat.Prime 2039 := by norm_num
theorem pr28547 : Nat.Prime 28547 := 
  lucas 2 [2, 7, 2039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr2039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3751301 : Nat.Prime 3751301 := 
  lucas 3 [2, 2, 5, 5, 7, 23, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr23, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7502603 : Nat.Prime 7502603 := 
  lucas 2 [2, 3751301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3751301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3916358767 : Nat.Prime 3916358767 := 
  lucas 3 [2, 3, 3, 29, 7502603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr7502603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26273069024564023 : PrimeCert.Good 11 26273069024564023 :=
  fun _ => ⟨3, by decide, by decide, success [5, 47, 28547, 3916358767] ⟨pr5, pr47, pr28547, pr3916358767, trivial⟩ (by decide +kernel)⟩
theorem item26287301952965383 : PrimeCert.Good 11 26287301952965383 :=
  composite 11 (by decide +kernel)
theorem item26366813150703523 : PrimeCert.Good 11 26366813150703523 :=
  composite 193 (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr667727 : Nat.Prime 667727 := 
  lucas 5 [2, 17, 41, 479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr41, pr479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2521 : Nat.Prime 2521 := by norm_num
theorem pr93448923825239 : Nat.Prime 93448923825239 := 
  lucas 11 [2, 41, 677, 2521, 667727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr677, pr2521, pr667727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26446045442542639 : PrimeCert.Good 11 26446045442542639 :=
  fun _ => ⟨1, by decide, by decide, success [283, 93448923825239] ⟨pr283, pr93448923825239, trivial⟩ (by decide +kernel)⟩
theorem item26450203888833883 : PrimeCert.Good 11 26450203888833883 :=
  composite 547 (by decide +kernel)
theorem item26472794435076823 : PrimeCert.Good 11 26472794435076823 :=
  composite 59 (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr74959 : Nat.Prime 74959 := 
  lucas 3 [2, 3, 13, 31, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr31, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1649099 : Nat.Prime 1649099 := 
  lucas 2 [2, 11, 74959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr74959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr74413 : Nat.Prime 74413 := 
  lucas 5 [2, 2, 3, 3, 3, 13, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5208911 : Nat.Prime 5208911 := 
  lucas 7 [2, 5, 7, 74413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr74413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5308626131294803 : Nat.Prime 5308626131294803 := 
  lucas 3 [2, 3, 103, 1649099, 5208911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr1649099, pr5208911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26543130656474527 : PrimeCert.Good 11 26543130656474527 :=
  fun _ => ⟨9, by decide, by decide, success [5, 5308626131294803] ⟨pr5, pr5308626131294803, trivial⟩ (by decide +kernel)⟩
theorem item26558310898469851 : PrimeCert.Good 11 26558310898469851 :=
  composite 873781 (by decide +kernel)
theorem item26578760384196115 : PrimeCert.Good 11 26578760384196115 :=
  composite 5 (by decide +kernel)
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr78787 : Nat.Prime 78787 := 
  lucas 2 [2, 3, 3, 3, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr4111 : Nat.Prime 4111 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr26635444708367111 : Nat.Prime 26635444708367111 := 
  lucas 7 [2, 5, 7, 7, 11, 11, 19, 73, 4111, 78787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr11, pr11, pr19, pr73, pr4111, pr78787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item26635444708367239 : PrimeCert.Good 11 26635444708367239 :=
  fun _ => ⟨7, by decide, by decide, success [26635444708367111] ⟨pr26635444708367111, trivial⟩ (by decide +kernel)⟩
theorem item26645541123706639 : PrimeCert.Good 11 26645541123706639 :=
  composite 163 (by decide +kernel)
theorem item26716450522362631 : PrimeCert.Good 11 26716450522362631 :=
  composite 15401 (by decide +kernel)
theorem item26740567372928803 : PrimeCert.Good 11 26740567372928803 :=
  composite 67 (by decide +kernel)
def entries : List ℕ := [23465120288774623, 23473533829990939, 23507433765943927, 23521423121911051, 23551431153704539, 23797539324389527, 23823591044620651, 23849843608626631, 24116639249253751, 24127628466973903, 24159184590922207, 24176417768042443, 24203331410566939, 24214045254647623, 24241987562666983, 24269189930555551, 24288290340471187, 24362453698636183, 24378128868871303, 24414043562033623, 24451004095295551, 24535027087050031, 24549389742251851, 24686735915943151, 24700759852657939, 24703313699326903, 24704993591188639, 24728509799775079, 24756317532269107, 24775740951552403, 24782596021908187, 24871058656517203, 24887163854295331, 24962665099318783, 25070257082844079, 25158335823760507, 25194427160155387, 25238716133166187, 25310152128619087, 25324685506012939, 25365950418165883, 25371868973826607, 25440883615236751, 25794631724119927, 25937942252473987, 26002877672915431, 26010798242728219, 26082773612550727, 26104910652076183, 26121576395243779, 26176692161167027, 26188786816918387, 26263429299979603, 26273069024564023, 26287301952965383, 26366813150703523, 26446045442542639, 26450203888833883, 26472794435076823, 26543130656474527, 26558310898469851, 26578760384196115, 26635444708367239, 26645541123706639, 26716450522362631, 26740567372928803]
theorem checked : Safe (PrimeCert.Good 11) entries :=
  cons item23465120288774623 (
  cons item23473533829990939 (
  cons item23507433765943927 (
  cons item23521423121911051 (
  cons item23551431153704539 (
  cons item23797539324389527 (
  cons item23823591044620651 (
  cons item23849843608626631 (
  cons item24116639249253751 (
  cons item24127628466973903 (
  cons item24159184590922207 (
  cons item24176417768042443 (
  cons item24203331410566939 (
  cons item24214045254647623 (
  cons item24241987562666983 (
  cons item24269189930555551 (
  cons item24288290340471187 (
  cons item24362453698636183 (
  cons item24378128868871303 (
  cons item24414043562033623 (
  cons item24451004095295551 (
  cons item24535027087050031 (
  cons item24549389742251851 (
  cons item24686735915943151 (
  cons item24700759852657939 (
  cons item24703313699326903 (
  cons item24704993591188639 (
  cons item24728509799775079 (
  cons item24756317532269107 (
  cons item24775740951552403 (
  cons item24782596021908187 (
  cons item24871058656517203 (
  cons item24887163854295331 (
  cons item24962665099318783 (
  cons item25070257082844079 (
  cons item25158335823760507 (
  cons item25194427160155387 (
  cons item25238716133166187 (
  cons item25310152128619087 (
  cons item25324685506012939 (
  cons item25365950418165883 (
  cons item25371868973826607 (
  cons item25440883615236751 (
  cons item25794631724119927 (
  cons item25937942252473987 (
  cons item26002877672915431 (
  cons item26010798242728219 (
  cons item26082773612550727 (
  cons item26104910652076183 (
  cons item26121576395243779 (
  cons item26176692161167027 (
  cons item26188786816918387 (
  cons item26263429299979603 (
  cons item26273069024564023 (
  cons item26287301952965383 (
  cons item26366813150703523 (
  cons item26446045442542639 (
  cons item26450203888833883 (
  cons item26472794435076823 (
  cons item26543130656474527 (
  cons item26558310898469851 (
  cons item26578760384196115 (
  cons item26635444708367239 (
  cons item26645541123706639 (
  cons item26716450522362631 (
  cons item26740567372928803 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
end Sieve.Rem7b7
