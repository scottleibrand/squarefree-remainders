import Basic
namespace Sieve.Rem14b15
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr47609 : Nat.Prime 47609 := 
  lucas 6 [2, 2, 2, 11, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95219 : Nat.Prime 95219 := 
  lucas 2 [2, 47609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240033768341 : Nat.Prime 240033768341 := 
  lucas 2 [2, 2, 5, 241, 523, 95219] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr241, pr523, pr95219, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13376601842107249 : Nat.Prime 13376601842107249 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 3, 3, 43, 240033768341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr43, pr240033768341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item200649027631610783 : Certify.Good 14 200649027631610783 :=
  ⟨11, by decide, by decide, by decide, success [3, 5, 13376601842107249] ⟨pr3, pr5, pr13376601842107249, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr10301 : Nat.Prime 10301 := 
  lucas 2 [2, 2, 5, 5, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1307 : Nat.Prime 1307 := by norm_num
theorem pr10457 : Nat.Prime 10457 := 
  lucas 3 [2, 2, 2, 1307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr610651 : Nat.Prime 610651 := 
  lucas 2 [2, 3, 3, 5, 5, 23, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr23, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr19501553706379 : Nat.Prime 19501553706379 := 
  lucas 3 [2, 3, 509, 10457, 610651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr509, pr10457, pr610651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item200885504729412127 : Certify.Good 14 200885504729412127 :=
  ⟨11, by decide, by decide, by decide, success [10301, 19501553706379] ⟨pr10301, pr19501553706379, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7561 : Nat.Prime 7561 := by norm_num
theorem pr8521 : Nat.Prime 8521 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr633818224681 : Nat.Prime 633818224681 := 
  lucas 13 [2, 2, 2, 3, 5, 173, 3583, 8521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr173, pr3583, pr8521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3802909348087 : Nat.Prime 3802909348087 := 
  lucas 5 [2, 3, 633818224681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr633818224681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item201276583066201673 : Certify.Good 14 201276583066201673 :=
  ⟨10, by decide, by decide, by decide, success [7, 7561, 3802909348087] ⟨pr7, pr7561, pr3802909348087, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr751 : Nat.Prime 751 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr12251 : Nat.Prime 12251 := 
  lucas 2 [2, 5, 5, 5, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr13544240063 : Nat.Prime 13544240063 := 
  lucas 5 [2, 521, 1061, 12251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr521, pr1061, pr12251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33587033596707527 : Nat.Prime 33587033596707527 := 
  lucas 5 [2, 13, 127, 751, 13544240063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr127, pr751, pr13544240063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr201522201580245163 : Nat.Prime 201522201580245163 := 
  lucas 3 [2, 3, 33587033596707527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr33587033596707527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item201522201580246187 : Certify.Good 14 201522201580246187 :=
  ⟨10, by decide, by decide, by decide, success [201522201580245163] ⟨pr201522201580245163, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1389191 : Nat.Prime 1389191 := 
  lucas 11 [2, 5, 11, 73, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr73, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2778383 : Nat.Prime 2778383 := 
  lucas 5 [2, 1389191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1389191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr72237959 : Nat.Prime 72237959 := 
  lucas 17 [2, 13, 2778383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr2778383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr558459691 : Nat.Prime 558459691 := 
  lucas 3 [2, 3, 5, 17, 79, 83, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr79, pr83, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item201709941308057441 : Certify.Good 14 201709941308057441 :=
  ⟨12, by decide, by decide, by decide, success [5, 72237959, 558459691] ⟨pr5, pr72237959, pr558459691, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr109859 : Nat.Prime 109859 := 
  lucas 2 [2, 7, 7, 19, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr19, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5639 : Nat.Prime 5639 := by norm_num
theorem pr2482935563209 : Nat.Prime 2482935563209 := 
  lucas 7 [2, 2, 2, 3, 167, 5639, 109859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr167, pr5639, pr109859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr819368735858971 : Nat.Prime 819368735858971 := 
  lucas 2 [2, 3, 5, 11, 2482935563209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr2482935563209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item202384077757169933 : Certify.Good 14 202384077757169933 :=
  ⟨12, by decide, by decide, by decide, success [13, 19, 819368735858971] ⟨pr13, pr19, pr819368735858971, trivial⟩ (by decide +kernel)⟩
theorem pr2237 : Nat.Prime 2237 := by norm_num
theorem pr7549 : Nat.Prime 7549 := by norm_num
theorem pr1358821 : Nat.Prime 1358821 := 
  lucas 2 [2, 2, 3, 3, 5, 7549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18523 : Nat.Prime 18523 := 
  lucas 3 [2, 3, 3, 3, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr444553 : Nat.Prime 444553 := 
  lucas 5 [2, 2, 2, 3, 18523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr18523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13336591 : Nat.Prime 13336591 := 
  lucas 6 [2, 3, 5, 444553] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr444553, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item202695016496375099 : Certify.Good 14 202695016496375099 :=
  ⟨6, by decide, by decide, by decide, success [5, 2237, 1358821, 13336591] ⟨pr5, pr2237, pr1358821, pr13336591, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr215804053 : Nat.Prime 215804053 := 
  lucas 23 [2, 2, 3, 3, 17, 19, 67, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr19, pr67, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr45893 : Nat.Prime 45893 := 
  lucas 2 [2, 2, 7, 11, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr11, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr39192623 : Nat.Prime 39192623 := 
  lucas 5 [2, 7, 61, 45893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr61, pr45893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67663415128808153 : Nat.Prime 67663415128808153 := 
  lucas 3 [2, 2, 2, 39192623, 215804053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr39192623, pr215804053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item202990245386424491 : Certify.Good 14 202990245386424491 :=
  ⟨5, by decide, by decide, by decide, success [3, 67663415128808153] ⟨pr3, pr67663415128808153, trivial⟩ (by decide +kernel)⟩
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr41189 : Nat.Prime 41189 := 
  lucas 2 [2, 2, 7, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr374041 : Nat.Prime 374041 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr235933093489 : Nat.Prime 235933093489 := 
  lucas 13 [2, 2, 2, 2, 3, 17, 773, 374041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr773, pr374041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item204074811942086857 : Certify.Good 14 204074811942086857 :=
  ⟨4, by decide, by decide, by decide, success [3, 7, 41189, 235933093489] ⟨pr3, pr7, pr41189, pr235933093489, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr140689 : Nat.Prime 140689 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3209 : Nat.Prime 3209 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr9359715973 : Nat.Prime 9359715973 := 
  lucas 2 [2, 2, 3, 89, 2731, 3209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr89, pr2731, pr3209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item204105407481436567 : Certify.Good 14 204105407481436567 :=
  ⟨5, by decide, by decide, by decide, success [5, 31, 140689, 9359715973] ⟨pr5, pr31, pr140689, pr9359715973, trivial⟩ (by decide +kernel)⟩
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr22147 : Nat.Prime 22147 := 
  lucas 5 [2, 3, 3691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr133201 : Nat.Prime 133201 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 5, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr10909 : Nat.Prime 10909 := 
  lucas 2 [2, 2, 3, 3, 3, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr204224292625025159 : Nat.Prime 204224292625025159 := 
  lucas 7 [2, 19, 167, 10909, 22147, 133201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr167, pr10909, pr22147, pr133201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item204224292625025191 : Certify.Good 14 204224292625025191 :=
  ⟨5, by decide, by decide, by decide, success [204224292625025159] ⟨pr204224292625025159, trivial⟩ (by decide +kernel)⟩
theorem pr21377 : Nat.Prime 21377 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr125669 : Nat.Prime 125669 := 
  lucas 2 [2, 2, 89, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3770071 : Nat.Prime 3770071 := 
  lucas 6 [2, 3, 5, 125669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr125669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1912376054893 : Nat.Prime 1912376054893 := 
  lucas 2 [2, 2, 3, 41, 1031, 3770071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr1031, pr3770071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item204404314627239329 : Certify.Good 14 204404314627239329 :=
  ⟨10, by decide, by decide, by decide, success [5, 21377, 1912376054893] ⟨pr5, pr21377, pr1912376054893, trivial⟩ (by decide +kernel)⟩
theorem pr3541 : Nat.Prime 3541 := by norm_num
theorem pr99149 : Nat.Prime 99149 := 
  lucas 2 [2, 2, 7, 3541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr3541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr597803 : Nat.Prime 597803 := 
  lucas 2 [2, 499, 599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr499, pr599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr222382717 : Nat.Prime 222382717 := 
  lucas 2 [2, 2, 3, 31, 597803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr597803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item204416501576621791 : Certify.Good 14 204416501576621791 :=
  ⟨11, by decide, by decide, by decide, success [73, 127, 99149, 222382717] ⟨pr73, pr127, pr99149, pr222382717, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr14669 : Nat.Prime 14669 := 
  lucas 2 [2, 2, 19, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29339 : Nat.Prime 29339 := 
  lucas 2 [2, 14669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58679 : Nat.Prime 58679 := 
  lucas 11 [2, 29339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27583859521 : Nat.Prime 27583859521 := 
  lucas 34 [2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 19, 23, 31, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr19, pr23, pr31, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item205561348189762441 : Certify.Good 14 205561348189762441 :=
  ⟨11, by decide, by decide, by decide, success [127, 58679, 27583859521] ⟨pr127, pr58679, pr27583859521, trivial⟩ (by decide +kernel)⟩
theorem pr9539 : Nat.Prime 9539 := by norm_num
theorem pr19079 : Nat.Prime 19079 := 
  lucas 7 [2, 9539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr8101 : Nat.Prime 8101 := by norm_num
theorem pr17968019 : Nat.Prime 17968019 := 
  lucas 2 [2, 1109, 8101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1109, pr8101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr403146717373177 : Nat.Prime 403146717373177 := 
  lucas 11 [2, 2, 2, 3, 7, 7, 19079, 17968019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr19079, pr17968019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4031467173731771 : Nat.Prime 4031467173731771 := 
  lucas 2 [2, 5, 403146717373177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr403146717373177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item205604825860324417 : Certify.Good 14 205604825860324417 :=
  ⟨12, by decide, by decide, by decide, success [3, 17, 4031467173731771] ⟨pr3, pr17, pr4031467173731771, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr268921 : Nat.Prime 268921 := 
  lucas 19 [2, 2, 2, 3, 3, 3, 3, 5, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12433 : Nat.Prime 12433 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10145329 : Nat.Prime 10145329 := 
  lucas 7 [2, 2, 2, 2, 3, 17, 12433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr17, pr12433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92761928680307 : Nat.Prime 92761928680307 := 
  lucas 2 [2, 17, 268921, 10145329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr268921, pr10145329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item205838719741601489 : Certify.Good 14 205838719741601489 :=
  ⟨8, by decide, by decide, by decide, success [7, 317, 92761928680307] ⟨pr7, pr317, pr92761928680307, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr1918817 : Nat.Prime 1918817 := 
  lucas 3 [2, 2, 2, 2, 2, 61, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr61, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1057153037981 : Nat.Prime 1057153037981 := 
  lucas 3 [2, 2, 5, 13, 13, 163, 1918817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13, pr13, pr163, pr1918817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item207090994375288003 : Certify.Good 14 207090994375288003 :=
  ⟨3, by decide, by decide, by decide, success [5, 7, 29, 193, 1057153037981] ⟨pr5, pr7, pr29, pr193, pr1057153037981, trivial⟩ (by decide +kernel)⟩
theorem pr52793201 : Nat.Prime 52793201 := 
  lucas 3 [2, 2, 2, 2, 5, 5, 59, 2237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr5, pr59, pr2237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr162497472679 : Nat.Prime 162497472679 := 
  lucas 3 [2, 3, 3, 3, 3, 19, 52793201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr19, pr52793201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1949969672149 : Nat.Prime 1949969672149 := 
  lucas 2 [2, 2, 3, 162497472679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr162497472679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5927907803332961 : Nat.Prime 5927907803332961 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 19, 1949969672149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr19, pr1949969672149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item207476773116653891 : Certify.Good 14 207476773116653891 :=
  ⟨8, by decide, by decide, by decide, success [5, 7, 5927907803332961] ⟨pr5, pr7, pr5927907803332961, trivial⟩ (by decide +kernel)⟩
theorem pr4027 : Nat.Prime 4027 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr31079 : Nat.Prime 31079 := 
  lucas 11 [2, 41, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr190357 : Nat.Prime 190357 := 
  lucas 6 [2, 2, 3, 29, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50254249 : Nat.Prime 50254249 := 
  lucas 13 [2, 2, 2, 3, 11, 190357] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11, pr190357, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item207556048174535909 : Certify.Good 14 207556048174535909 :=
  ⟨11, by decide, by decide, by decide, success [3, 11, 4027, 31079, 50254249] ⟨pr3, pr11, pr4027, pr31079, pr50254249, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr13697 : Nat.Prime 13697 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr273941 : Nat.Prime 273941 := 
  lucas 2 [2, 2, 5, 13697] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr13697, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr685400383 : Nat.Prime 685400383 := 
  lucas 3 [2, 3, 3, 139, 273941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr139, pr273941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr208247837158364551 : Nat.Prime 208247837158364551 := 
  lucas 7 [2, 3, 5, 5, 47, 71, 607, 685400383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr47, pr71, pr607, pr685400383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item208247837158364807 : Certify.Good 14 208247837158364807 :=
  ⟨8, by decide, by decide, by decide, success [208247837158364551] ⟨pr208247837158364551, trivial⟩ (by decide +kernel)⟩
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr310969 : Nat.Prime 310969 := 
  lucas 22 [2, 2, 2, 3, 3, 7, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25499459 : Nat.Prime 25499459 := 
  lucas 2 [2, 41, 310969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr310969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr50998919 : Nat.Prime 50998919 := 
  lucas 11 [2, 25499459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25499459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr1947359 : Nat.Prime 1947359 := 
  lucas 7 [2, 7, 7, 31, 641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr31, pr641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41711545640066821 : Nat.Prime 41711545640066821 := 
  lucas 2 [2, 2, 3, 5, 7, 1947359, 50998919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr1947359, pr50998919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item208557728200334137 : Certify.Good 14 208557728200334137 :=
  ⟨5, by decide, by decide, by decide, success [5, 41711545640066821] ⟨pr5, pr41711545640066821, trivial⟩ (by decide +kernel)⟩
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr3119 : Nat.Prime 3119 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr5785511 : Nat.Prime 5785511 := 
  lucas 7 [2, 5, 41, 103, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr41, pr103, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item209563634627324849 : Certify.Good 14 209563634627324849 :=
  ⟨14, by decide, by decide, by decide, success [5, 7, 449, 739, 3119, 5785511] ⟨pr5, pr7, pr449, pr739, pr3119, pr5785511, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [200649027631610783, 200885504729412127, 201276583066201673, 201522201580246187, 201709941308057441, 202384077757169933, 202695016496375099, 202990245386424491, 204074811942086857, 204105407481436567, 204224292625025191, 204404314627239329, 204416501576621791, 205561348189762441, 205604825860324417, 205838719741601489, 207090994375288003, 207476773116653891, 207556048174535909, 208247837158364807, 208557728200334137, 209563634627324849]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item200649027631610783 (
  cons item200885504729412127 (
  cons item201276583066201673 (
  cons item201522201580246187 (
  cons item201709941308057441 (
  cons item202384077757169933 (
  cons item202695016496375099 (
  cons item202990245386424491 (
  cons item204074811942086857 (
  cons item204105407481436567 (
  cons item204224292625025191 (
  cons item204404314627239329 (
  cons item204416501576621791 (
  cons item205561348189762441 (
  cons item205604825860324417 (
  cons item205838719741601489 (
  cons item207090994375288003 (
  cons item207476773116653891 (
  cons item207556048174535909 (
  cons item208247837158364807 (
  cons item208557728200334137 (
  cons item209563634627324849 (nil))))))))))))))))))))))
end Sieve.Rem14b15
