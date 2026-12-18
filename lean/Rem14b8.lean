import Basic
namespace Sieve.Rem14b8
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr32173 : Nat.Prime 32173 := 
  lucas 5 [2, 2, 3, 7, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr965191 : Nat.Prime 965191 := 
  lucas 6 [2, 3, 5, 32173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr32173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57911461 : Nat.Prime 57911461 := 
  lucas 2 [2, 2, 3, 5, 965191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr965191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr1771397 : Nat.Prime 1771397 := 
  lucas 2 [2, 2, 11, 127, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr127, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr88569851 : Nat.Prime 88569851 := 
  lucas 2 [2, 5, 5, 1771397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr1771397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item107713398911210579 : Certify.Good 14 107713398911210579 :=
  ⟨11, by decide, by decide, by decide, success [3, 7, 57911461, 88569851] ⟨pr3, pr7, pr57911461, pr88569851, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr5861 : Nat.Prime 5861 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr6733 : Nat.Prime 6733 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2105651489 : Nat.Prime 2105651489 := 
  lucas 3 [2, 2, 2, 2, 2, 29, 337, 6733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr29, pr337, pr6733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108417647367199829 : Certify.Good 14 108417647367199829 :=
  ⟨6, by decide, by decide, by decide, success [5, 7, 251, 5861, 2105651489] ⟨pr5, pr7, pr251, pr5861, pr2105651489, trivial⟩ (by decide +kernel)⟩
theorem pr1319 : Nat.Prime 1319 := by norm_num
theorem pr3833 : Nat.Prime 3833 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr3045451 : Nat.Prime 3045451 := 
  lucas 3 [2, 3, 5, 5, 79, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr79, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item108964348536425537 : Certify.Good 14 108964348536425537 :=
  ⟨3, by decide, by decide, by decide, success [3, 7, 337, 1319, 3833, 3045451] ⟨pr3, pr7, pr337, pr1319, pr3833, pr3045451, trivial⟩ (by decide +kernel)⟩
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr2111 : Nat.Prime 2111 := by norm_num
theorem pr4943963 : Nat.Prime 4943963 := 
  lucas 2 [2, 1171, 2111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1171, pr2111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr15259921 : Nat.Prime 15259921 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 13, 67, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr67, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22157405293 : Nat.Prime 22157405293 := 
  lucas 5 [2, 2, 3, 11, 11, 15259921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr11, pr15259921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item109545391944596191 : Certify.Good 14 109545391944596191 :=
  ⟨5, by decide, by decide, by decide, success [4943963, 22157405293] ⟨pr4943963, pr22157405293, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr927370571 : Nat.Prime 927370571 := 
  lucas 2 [2, 5, 7, 7, 17, 163, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr17, pr163, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr22259 : Nat.Prime 22259 := 
  lucas 2 [2, 31, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr21922166715362119 : Nat.Prime 21922166715362119 := 
  lucas 6 [2, 3, 3, 59, 22259, 927370571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr59, pr22259, pr927370571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item109610833576811107 : Certify.Good 14 109610833576811107 :=
  ⟨9, by decide, by decide, by decide, success [5, 21922166715362119] ⟨pr5, pr21922166715362119, trivial⟩ (by decide +kernel)⟩
theorem pr6037 : Nat.Prime 6037 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr43951 : Nat.Prime 43951 := 
  lucas 6 [2, 3, 5, 5, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr149251 : Nat.Prime 149251 := 
  lucas 2 [2, 3, 5, 5, 5, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr895507 : Nat.Prime 895507 := 
  lucas 13 [2, 3, 149251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr149251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59103463 : Nat.Prime 59103463 := 
  lucas 3 [2, 3, 11, 895507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr895507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item109774357679445131 : Certify.Good 14 109774357679445131 :=
  ⟨6, by decide, by decide, by decide, success [7, 6037, 43951, 59103463] ⟨pr7, pr6037, pr43951, pr59103463, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr11471 : Nat.Prime 11471 := 
  lucas 11 [2, 5, 31, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr31, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr12743 : Nat.Prime 12743 := 
  lucas 5 [2, 23, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr175471111 : Nat.Prime 175471111 := 
  lucas 6 [2, 3, 3, 3, 3, 5, 17, 12743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr17, pr12743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2293 : Nat.Prime 2293 := by norm_num
theorem pr13759 : Nat.Prime 13759 := 
  lucas 6 [2, 3, 2293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9657228064997 : Nat.Prime 9657228064997 := 
  lucas 2 [2, 2, 13759, 175471111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13759, pr175471111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item110778063133584683 : Certify.Good 14 110778063133584683 :=
  ⟨12, by decide, by decide, by decide, success [11471, 9657228064997] ⟨pr11471, pr9657228064997, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr6894977 : Nat.Prime 6894977 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 11, 59, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr59, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr7320983 : Nat.Prime 7320983 := 
  lucas 5 [2, 17, 163, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr163, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item111102098694664639 : Certify.Good 14 111102098694664639 :=
  ⟨11, by decide, by decide, by decide, success [31, 71, 6894977, 7320983] ⟨pr31, pr71, pr6894977, pr7320983, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr511213 : Nat.Prime 511213 := 
  lucas 2 [2, 2, 3, 13, 29, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr29, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr799921 : Nat.Prime 799921 := 
  lucas 7 [2, 2, 2, 2, 3, 3, 5, 11, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr11, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item111807599825110799 : Certify.Good 14 111807599825110799 :=
  ⟨2, by decide, by decide, by decide, success [5, 149, 367, 511213, 799921] ⟨pr5, pr149, pr367, pr511213, pr799921, trivial⟩ (by decide +kernel)⟩
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr123401 : Nat.Prime 123401 := 
  lucas 3 [2, 2, 2, 5, 5, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6170051 : Nat.Prime 6170051 := 
  lucas 2 [2, 5, 5, 123401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr123401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr16141 : Nat.Prime 16141 := 
  lucas 6 [2, 2, 3, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2939 : Nat.Prime 2939 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr111810384333949319 : Nat.Prime 111810384333949319 := 
  lucas 7 [2, 191, 2939, 16141, 6170051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr191, pr2939, pr16141, pr6170051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item111810384333951367 : Certify.Good 14 111810384333951367 :=
  ⟨11, by decide, by decide, by decide, success [111810384333949319] ⟨pr111810384333949319, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr1459 : Nat.Prime 1459 := by norm_num
theorem pr93377 : Nat.Prime 93377 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62936099 : Nat.Prime 62936099 := 
  lucas 2 [2, 337, 93377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr337, pr93377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6451 : Nat.Prime 6451 := by norm_num
theorem pr812001549299 : Nat.Prime 812001549299 := 
  lucas 2 [2, 6451, 62936099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6451, pr62936099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2382412545643267 : Nat.Prime 2382412545643267 := 
  lucas 2 [2, 3, 3, 163, 812001549299] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr163, pr812001549299, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item111973389645241741 : Certify.Good 14 111973389645241741 :=
  ⟨13, by decide, by decide, by decide, success [47, 2382412545643267] ⟨pr47, pr2382412545643267, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr23633 : Nat.Prime 23633 := 
  lucas 5 [2, 2, 2, 2, 7, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr2032439 : Nat.Prime 2032439 := 
  lucas 13 [2, 43, 23633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr23633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr308930729 : Nat.Prime 308930729 := 
  lucas 3 [2, 2, 2, 19, 2032439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr2032439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26612528718977 : Nat.Prime 26612528718977 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 673, 308930729] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr673, pr308930729, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22514199296254543 : Nat.Prime 22514199296254543 := 
  lucas 3 [2, 3, 3, 47, 26612528718977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr26612528718977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item112570996481273227 : Certify.Good 14 112570996481273227 :=
  ⟨9, by decide, by decide, by decide, success [5, 22514199296254543] ⟨pr5, pr22514199296254543, trivial⟩ (by decide +kernel)⟩
theorem pr5009 : Nat.Prime 5009 := by norm_num
theorem pr3709 : Nat.Prime 3709 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr15161 : Nat.Prime 15161 := 
  lucas 3 [2, 2, 2, 5, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr3123167 : Nat.Prime 3123167 := 
  lucas 5 [2, 103, 15161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr15161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37599154421302297 : Nat.Prime 37599154421302297 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 3709, 5009, 3123167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr3709, pr5009, pr3123167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item112797463263910987 : Certify.Good 14 112797463263910987 :=
  ⟨12, by decide, by decide, by decide, success [3, 37599154421302297] ⟨pr3, pr37599154421302297, trivial⟩ (by decide +kernel)⟩
theorem pr9689 : Nat.Prime 9689 := by norm_num
theorem pr22181741 : Nat.Prime 22181741 := 
  lucas 3 [2, 2, 5, 7, 19, 31, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr19, pr31, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr138813335179 : Nat.Prime 138813335179 := 
  lucas 2 [2, 3, 7, 149, 22181741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr149, pr22181741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr555253340717 : Nat.Prime 555253340717 := 
  lucas 2 [2, 2, 138813335179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr138813335179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item112976841982347281 : Certify.Good 14 112976841982347281 :=
  ⟨3, by decide, by decide, by decide, success [3, 7, 9689, 555253340717] ⟨pr3, pr7, pr9689, pr555253340717, trivial⟩ (by decide +kernel)⟩
theorem pr12211 : Nat.Prime 12211 := 
  lucas 2 [2, 3, 5, 11, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr989507 : Nat.Prime 989507 := 
  lucas 2 [2, 7, 7, 23, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr23, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7916057 : Nat.Prime 7916057 := 
  lucas 3 [2, 2, 2, 989507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr989507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63328457 : Nat.Prime 63328457 := 
  lucas 3 [2, 2, 2, 7916057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7916057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109811544439 : Nat.Prime 109811544439 := 
  lucas 3 [2, 3, 17, 17, 63328457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr63328457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item113977245377294489 : Certify.Good 14 113977245377294489 :=
  ⟨10, by decide, by decide, by decide, success [5, 17, 12211, 109811544439] ⟨pr5, pr17, pr12211, pr109811544439, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr510919 : Nat.Prime 510919 := 
  lucas 3 [2, 3, 17, 5009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr5009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21458599 : Nat.Prime 21458599 := 
  lucas 3 [2, 3, 7, 510919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr510919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257503189 : Nat.Prime 257503189 := 
  lucas 2 [2, 2, 3, 21458599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr21458599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2239 : Nat.Prime 2239 := by norm_num
theorem pr1048167245830879 : Nat.Prime 1048167245830879 := 
  lucas 6 [2, 3, 3, 101, 2239, 257503189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr101, pr2239, pr257503189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item114250229795569907 : Certify.Good 14 114250229795569907 :=
  ⟨12, by decide, by decide, by decide, success [109, 1048167245830879] ⟨pr109, pr1048167245830879, trivial⟩ (by decide +kernel)⟩
theorem pr1559 : Nat.Prime 1559 := by norm_num
theorem pr6679 : Nat.Prime 6679 := by norm_num
theorem pr26717 : Nat.Prime 26717 := 
  lucas 2 [2, 2, 6679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5914556027 : Nat.Prime 5914556027 := 
  lucas 2 [2, 71, 1559, 26717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr1559, pr26717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41520183309541 : Nat.Prime 41520183309541 := 
  lucas 7 [2, 2, 3, 3, 3, 5, 13, 5914556027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr13, pr5914556027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1245605499286231 : Nat.Prime 1245605499286231 := 
  lucas 13 [2, 3, 5, 41520183309541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41520183309541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115841311433619491 : Certify.Good 14 115841311433619491 :=
  ⟨3, by decide, by decide, by decide, success [3, 31, 1245605499286231] ⟨pr3, pr31, pr1245605499286231, trivial⟩ (by decide +kernel)⟩
theorem pr3061 : Nat.Prime 3061 := by norm_num
theorem pr6772028291029 : Nat.Prime 6772028291029 := 
  lucas 2 [2, 2, 3, 3, 7, 11, 13, 29, 29, 73, 3061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr11, pr13, pr29, pr29, pr73, pr3061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item115903264200963383 : Certify.Good 14 115903264200963383 :=
  ⟨11, by decide, by decide, by decide, success [3, 5, 7, 163, 6772028291029] ⟨pr3, pr5, pr7, pr163, pr6772028291029, trivial⟩ (by decide +kernel)⟩
theorem pr11833 : Nat.Prime 11833 := 
  lucas 5 [2, 2, 2, 3, 17, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr8713 : Nat.Prime 8713 := by norm_num
theorem pr139409 : Nat.Prime 139409 := 
  lucas 3 [2, 2, 2, 2, 8713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr8713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr278819 : Nat.Prime 278819 := 
  lucas 2 [2, 139409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1135908607 : Nat.Prime 1135908607 := 
  lucas 5 [2, 3, 7, 97, 278819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr97, pr278819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item116763761270591689 : Certify.Good 14 116763761270591689 :=
  ⟨13, by decide, by decide, by decide, success [7, 17, 73, 11833, 1135908607] ⟨pr7, pr17, pr73, pr11833, pr1135908607, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr10227907 : Nat.Prime 10227907 := 
  lucas 5 [2, 3, 3, 13, 109, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr109, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75401 : Nat.Prime 75401 := 
  lucas 3 [2, 2, 2, 5, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11762557 : Nat.Prime 11762557 := 
  lucas 6 [2, 2, 3, 13, 75401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr75401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item117058067923087883 : Certify.Good 14 117058067923087883 :=
  ⟨8, by decide, by decide, by decide, success [7, 139, 10227907, 11762557] ⟨pr7, pr139, pr10227907, pr11762557, trivial⟩ (by decide +kernel)⟩
theorem pr23599 : Nat.Prime 23599 := 
  lucas 3 [2, 3, 3, 3, 19, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2076713 : Nat.Prime 2076713 := 
  lucas 3 [2, 2, 2, 11, 23599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr23599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr14629 : Nat.Prime 14629 := 
  lucas 2 [2, 2, 3, 23, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4973861 : Nat.Prime 4973861 := 
  lucas 2 [2, 2, 5, 17, 14629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr17, pr14629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8057654821 : Nat.Prime 8057654821 := 
  lucas 17 [2, 2, 3, 3, 3, 3, 5, 4973861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr4973861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item117134055613983739 : Certify.Good 14 117134055613983739 :=
  ⟨7, by decide, by decide, by decide, success [7, 2076713, 8057654821] ⟨pr7, pr2076713, pr8057654821, trivial⟩ (by decide +kernel)⟩
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr2411 : Nat.Prime 2411 := by norm_num
theorem pr48221 : Nat.Prime 48221 := 
  lucas 2 [2, 2, 5, 2411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr2411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr96443 : Nat.Prime 96443 := 
  lucas 2 [2, 48221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr48221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5909255497 : Nat.Prime 5909255497 := 
  lucas 5 [2, 2, 2, 3, 3, 23, 37, 96443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr23, pr37, pr96443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item118498873679126257 : Certify.Good 14 118498873679126257 :=
  ⟨11, by decide, by decide, by decide, success [59, 283, 1201, 5909255497] ⟨pr59, pr283, pr1201, pr5909255497, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [107713398911210579, 108417647367199829, 108964348536425537, 109545391944596191, 109610833576811107, 109774357679445131, 110778063133584683, 111102098694664639, 111807599825110799, 111810384333951367, 111973389645241741, 112570996481273227, 112797463263910987, 112976841982347281, 113977245377294489, 114250229795569907, 115841311433619491, 115903264200963383, 116763761270591689, 117058067923087883, 117134055613983739, 118498873679126257]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item107713398911210579 (
  cons item108417647367199829 (
  cons item108964348536425537 (
  cons item109545391944596191 (
  cons item109610833576811107 (
  cons item109774357679445131 (
  cons item110778063133584683 (
  cons item111102098694664639 (
  cons item111807599825110799 (
  cons item111810384333951367 (
  cons item111973389645241741 (
  cons item112570996481273227 (
  cons item112797463263910987 (
  cons item112976841982347281 (
  cons item113977245377294489 (
  cons item114250229795569907 (
  cons item115841311433619491 (
  cons item115903264200963383 (
  cons item116763761270591689 (
  cons item117058067923087883 (
  cons item117134055613983739 (
  cons item118498873679126257 (nil))))))))))))))))))))))
end Sieve.Rem14b8
