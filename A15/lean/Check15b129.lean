import Extra
namespace Sieve.Check15b129
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr35031083 : Nat.Prime 35031083 := 
  lucas 2 [2, 37, 277, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr277, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr1471305487 : Nat.Prime 1471305487 := 
  lucas 3 [2, 3, 7, 35031083] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr35031083, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94163551169 : Nat.Prime 94163551169 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 1471305487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr1471305487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr2069 : Nat.Prime 2069 := by norm_num
theorem pr2111896359076285241 : Nat.Prime 2111896359076285241 := 
  lucas 7 [2, 2, 2, 5, 271, 2069, 94163551169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr271, pr2069, pr94163551169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2111896359076285273 : Extra.Classified 2111896359076285273 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2111896359076285241] ⟨pr2111896359076285241, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr1627 : Nat.Prime 1627 := by norm_num
theorem pr1009 : Nat.Prime 1009 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr8437259 : Nat.Prime 8437259 := 
  lucas 2 [2, 37, 113, 1009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr113, pr1009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17026388663 : Nat.Prime 17026388663 := 
  lucas 5 [2, 1009, 8437259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1009, pr8437259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2112411004217724883 : Extra.Classified 2112411004217724883 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [5, 101, 151, 1627, 17026388663] ⟨pr5, pr101, pr151, pr1627, pr17026388663, trivial⟩ (by decide +kernel)⟩
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr4567 : Nat.Prime 4567 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr56877419 : Nat.Prime 56877419 := 
  lucas 2 [2, 13, 479, 4567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr479, pr4567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12740541857 : Nat.Prime 12740541857 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 56877419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr56877419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331254088283 : Nat.Prime 331254088283 := 
  lucas 2 [2, 13, 12740541857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr12740541857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr441230445592957 : Nat.Prime 441230445592957 := 
  lucas 5 [2, 2, 3, 3, 37, 331254088283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37, pr331254088283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr301801624785582589 : Nat.Prime 301801624785582589 := 
  lucas 2 [2, 2, 3, 3, 19, 441230445592957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr441230445592957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2112611373499078379 : Extra.Classified 2112611373499078379 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 301801624785582589] ⟨pr7, pr301801624785582589, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr78823 : Nat.Prime 78823 := 
  lucas 3 [2, 3, 3, 29, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12138743 : Nat.Prime 12138743 := 
  lucas 5 [2, 7, 11, 78823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr78823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr140873080850380763 : Nat.Prime 140873080850380763 := 
  lucas 2 [2, 13, 13, 29, 53, 89, 251, 12138743] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr29, pr53, pr89, pr251, pr12138743, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2113096212755711957 : Extra.Classified 2113096212755711957 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 140873080850380763] ⟨pr3, pr5, pr140873080850380763, trivial⟩ (by decide +kernel)⟩
theorem pr27457 : Nat.Prime 27457 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr3691 : Nat.Prime 3691 := by norm_num
theorem pr132698833 : Nat.Prime 132698833 := 
  lucas 15 [2, 2, 2, 2, 3, 7, 107, 3691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr107, pr3691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr530795333 : Nat.Prime 530795333 := 
  lucas 2 [2, 2, 132698833] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr132698833, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr704451157938636817 : Nat.Prime 704451157938636817 := 
  lucas 5 [2, 2, 2, 2, 3, 19, 53, 27457, 530795333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr19, pr53, pr27457, pr530795333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2113353473815910459 : Extra.Classified 2113353473815910459 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 704451157938636817] ⟨pr3, pr704451157938636817, trivial⟩ (by decide +kernel)⟩
theorem pr4643 : Nat.Prime 4643 := by norm_num
theorem pr92861 : Nat.Prime 92861 := 
  lucas 2 [2, 2, 5, 4643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr4643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr281867 : Nat.Prime 281867 := 
  lucas 2 [2, 13, 37, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr4603 : Nat.Prime 4603 := by norm_num
theorem pr22772558075153 : Nat.Prime 22772558075153 := 
  lucas 3 [2, 2, 2, 2, 1097, 4603, 281867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1097, pr4603, pr281867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2114682515416782749 : Extra.Classified 2114682515416782749 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [92861, 22772558075153] ⟨pr92861, pr22772558075153, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr71879 : Nat.Prime 71879 := 
  lucas 11 [2, 83, 433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr83, pr433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr116461 : Nat.Prime 116461 := 
  lucas 2 [2, 2, 3, 3, 5, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3515862091981 : Nat.Prime 3515862091981 := 
  lucas 2 [2, 2, 3, 5, 7, 71879, 116461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr71879, pr116461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3797131059339481 : Nat.Prime 3797131059339481 := 
  lucas 14 [2, 2, 2, 3, 3, 3, 5, 3515862091981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr3515862091981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2115002000052090949 : Extra.Classified 2115002000052090949 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [557, 3797131059339481] ⟨pr557, pr3797131059339481, trivial⟩ (by decide +kernel)⟩
theorem pr2551 : Nat.Prime 2551 := by norm_num
theorem pr15307 : Nat.Prime 15307 := 
  lucas 3 [2, 3, 2551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr32353 : Nat.Prime 32353 := 
  lucas 15 [2, 2, 2, 2, 2, 3, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr194119 : Nat.Prime 194119 := 
  lucas 3 [2, 3, 32353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr32353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3449 : Nat.Prime 3449 := by norm_num
theorem pr1014007 : Nat.Prime 1014007 := 
  lucas 5 [2, 3, 7, 7, 3449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr3449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237277639 : Nat.Prime 237277639 := 
  lucas 6 [2, 3, 3, 13, 1014007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr1014007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2115125760489491857 : Extra.Classified 2115125760489491857 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 15307, 194119, 237277639] ⟨pr3, pr15307, pr194119, pr237277639, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr30881 : Nat.Prime 30881 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5435057 : Nat.Prime 5435057 := 
  lucas 3 [2, 2, 2, 2, 11, 30881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11, pr30881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98776725919 : Nat.Prime 98776725919 := 
  lucas 3 [2, 3, 13, 233, 5435057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr233, pr5435057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2115840041953851091 : Extra.Classified 2115840041953851091 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [89, 229, 1051, 98776725919] ⟨pr89, pr229, pr1051, pr98776725919, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr3817907 : Nat.Prime 3817907 := 
  lucas 2 [2, 1117, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1117, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3089 : Nat.Prime 3089 := by norm_num
theorem pr61781 : Nat.Prime 61781 := 
  lucas 2 [2, 2, 5, 3089] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3089, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr31261187 : Nat.Prime 31261187 := 
  lucas 2 [2, 11, 23, 61781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr61781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2116235714203223183 : Extra.Classified 2116235714203223183 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 17, 149, 3817907, 31261187] ⟨pr7, pr17, pr149, pr3817907, pr31261187, trivial⟩ (by decide +kernel)⟩
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr13337 : Nat.Prime 13337 := 
  lucas 3 [2, 2, 2, 1667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4267841 : Nat.Prime 4267841 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 13337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr13337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr659977720173157 : Nat.Prime 659977720173157 := 
  lucas 5 [2, 2, 3, 7, 11, 29, 29, 199, 4267841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr11, pr29, pr29, pr199, pr4267841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2116548548595314507 : Extra.Classified 2116548548595314507 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 1069, 659977720173157] ⟨pr3, pr1069, pr659977720173157, trivial⟩ (by decide +kernel)⟩
theorem pr4421 : Nat.Prime 4421 := by norm_num
theorem pr3719 : Nat.Prime 3719 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr6225607 : Nat.Prime 6225607 := 
  lucas 5 [2, 3, 3, 3, 31, 3719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr3719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31918687089001 : Nat.Prime 31918687089001 := 
  lucas 7 [2, 2, 2, 3, 5, 5, 5, 1709, 6225607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr1709, pr6225607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2116687734307101323 : Extra.Classified 2116687734307101323 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 4421, 31918687089001] ⟨pr3, pr5, pr4421, pr31918687089001, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr10798811 : Nat.Prime 10798811 := 
  lucas 2 [2, 5, 11, 127, 773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr127, pr773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64792867 : Nat.Prime 64792867 := 
  lucas 2 [2, 3, 10798811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr10798811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr1747 : Nat.Prime 1747 := by norm_num
theorem pr1556206637 : Nat.Prime 1556206637 := 
  lucas 2 [2, 2, 43, 1747, 5179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr1747, pr5179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2117452882768823891 : Extra.Classified 2117452882768823891 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 64792867, 1556206637] ⟨pr3, pr7, pr64792867, pr1556206637, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr2224063 : Nat.Prime 2224063 := 
  lucas 3 [2, 3, 3, 157, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr157, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9413 : Nat.Prime 9413 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr2912193941 : Nat.Prime 2912193941 := 
  lucas 2 [2, 2, 5, 31, 499, 9413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr499, pr9413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2117947213311746573 : Extra.Classified 2117947213311746573 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 109, 2224063, 2912193941] ⟨pr3, pr109, pr2224063, pr2912193941, trivial⟩ (by decide +kernel)⟩
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr11093 : Nat.Prime 11093 := 
  lucas 2 [2, 2, 47, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122011 : Nat.Prime 122011 := 
  lucas 2 [2, 3, 5, 7, 7, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2118253987844360599 : Extra.Classified 2118253987844360599 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 13, 31, 89, 2909, 11093, 122011] ⟨pr3, pr5, pr13, pr31, pr89, pr2909, pr11093, pr122011, trivial⟩ (by decide +kernel)⟩
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr20147 : Nat.Prime 20147 := 
  lucas 6 [2, 7, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4409 : Nat.Prime 4409 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr13177 : Nat.Prime 13177 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr922391 : Nat.Prime 922391 := 
  lucas 7 [2, 5, 7, 13177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73202794543 : Nat.Prime 73202794543 := 
  lucas 3 [2, 3, 3, 4409, 922391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr4409, pr922391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2119311600282292873 : Extra.Classified 2119311600282292873 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 479, 20147, 73202794543] ⟨pr3, pr479, pr20147, pr73202794543, trivial⟩ (by decide +kernel)⟩
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr213901 : Nat.Prime 213901 := 
  lucas 6 [2, 2, 3, 5, 5, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73387 : Nat.Prime 73387 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10567729 : Nat.Prime 10567729 := 
  lucas 22 [2, 2, 2, 2, 3, 3, 73387] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr73387, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2121604315558680341 : Extra.Classified 2121604315558680341 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 53, 5903, 213901, 10567729] ⟨pr3, pr53, pr5903, pr213901, pr10567729, trivial⟩ (by decide +kernel)⟩
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr11311 : Nat.Prime 11311 := 
  lucas 3 [2, 3, 5, 13, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67867 : Nat.Prime 67867 := 
  lucas 2 [2, 3, 11311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2307479 : Nat.Prime 2307479 := 
  lucas 11 [2, 17, 67867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr67867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6719 : Nat.Prime 6719 := by norm_num
theorem pr8277809 : Nat.Prime 8277809 := 
  lucas 3 [2, 2, 2, 2, 7, 11, 6719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr11, pr6719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2122049402551771571 : Extra.Classified 2122049402551771571 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 59, 269, 2307479, 8277809] ⟨pr7, pr59, pr269, pr2307479, pr8277809, trivial⟩ (by decide +kernel)⟩
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr919 : Nat.Prime 919 := by norm_num
theorem pr4127 : Nat.Prime 4127 := by norm_num
theorem pr109068678607591 : Nat.Prime 109068678607591 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 13, 919, 2731, 4127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr13, pr919, pr2731, pr4127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60642185305820597 : Nat.Prime 60642185305820597 := 
  lucas 2 [2, 2, 139, 109068678607591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr139, pr109068678607591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2122476485703720959 : Extra.Classified 2122476485703720959 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 7, 60642185305820597] ⟨pr5, pr7, pr60642185305820597, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr4951 : Nat.Prime 4951 := by norm_num
theorem pr59671 : Nat.Prime 59671 := 
  lucas 12 [2, 3, 3, 3, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7121 : Nat.Prime 7121 := by norm_num
theorem pr14243 : Nat.Prime 14243 := 
  lucas 2 [2, 7121] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7121, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr2934059 : Nat.Prime 2934059 := 
  lucas 2 [2, 103, 14243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr103, pr14243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2122823419313390923 : Extra.Classified 2122823419313390923 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [31, 79, 4951, 59671, 2934059] ⟨pr31, pr79, pr4951, pr59671, pr2934059, trivial⟩ (by decide +kernel)⟩
theorem pr3413 : Nat.Prime 3413 := by norm_num
theorem pr1419809 : Nat.Prime 1419809 := 
  lucas 3 [2, 2, 2, 2, 2, 13, 3413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr13, pr3413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr7753 : Nat.Prime 7753 := by norm_num
theorem pr31013 : Nat.Prime 31013 := 
  lucas 2 [2, 2, 7753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr49744853 : Nat.Prime 49744853 := 
  lucas 2 [2, 2, 401, 31013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr401, pr31013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2122871506621917437 : Extra.Classified 2122871506621917437 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 43, 233, 1419809, 49744853] ⟨pr3, pr43, pr233, pr1419809, pr49744853, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr11448193 : Nat.Prime 11448193 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 7, 4259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, pr4259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24179 : Nat.Prime 24179 := 
  lucas 2 [2, 7, 11, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36848797 : Nat.Prime 36848797 := 
  lucas 2 [2, 2, 3, 127, 24179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr127, pr24179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2123181819984941221 : Extra.Classified 2123181819984941221 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 719, 11448193, 36848797] ⟨pr7, pr719, pr11448193, pr36848797, trivial⟩ (by decide +kernel)⟩
theorem pr19211 : Nat.Prime 19211 := 
  lucas 6 [2, 5, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr110221 : Nat.Prime 110221 := 
  lucas 2 [2, 2, 3, 5, 11, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11027 : Nat.Prime 11027 := 
  lucas 2 [2, 37, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr286703 : Nat.Prime 286703 := 
  lucas 5 [2, 13, 11027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr11027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr334295699 : Nat.Prime 334295699 := 
  lucas 10 [2, 11, 53, 286703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr286703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2123568930799893271 : Extra.Classified 2123568930799893271 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 19211, 110221, 334295699] ⟨pr3, pr19211, pr110221, pr334295699, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr45361 : Nat.Prime 45361 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 3, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr816499 : Nat.Prime 816499 := 
  lucas 2 [2, 3, 3, 45361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr45361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87751 : Nat.Prime 87751 := 
  lucas 3 [2, 3, 3, 3, 5, 5, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr5, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4585510639937 : Nat.Prime 4585510639937 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 87751, 816499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr87751, pr816499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8886719620197907 : Nat.Prime 8886719620197907 := 
  lucas 3 [2, 3, 17, 19, 4585510639937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr19, pr4585510639937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2123925989227301821 : Extra.Classified 2123925989227301821 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [239, 8886719620197907] ⟨pr239, pr8886719620197907, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2111896359076285273, 2112411004217724883, 2112611373499078379, 2113096212755711957, 2113353473815910459, 2114682515416782749, 2115002000052090949, 2115125760489491857, 2115840041953851091, 2116235714203223183, 2116548548595314507, 2116687734307101323, 2117452882768823891, 2117947213311746573, 2118253987844360599, 2119311600282292873, 2121604315558680341, 2122049402551771571, 2122476485703720959, 2122823419313390923, 2122871506621917437, 2123181819984941221, 2123568930799893271, 2123925989227301821]
theorem checked : Safe Extra.Classified entries :=
  cons item2111896359076285273 (
  cons item2112411004217724883 (
  cons item2112611373499078379 (
  cons item2113096212755711957 (
  cons item2113353473815910459 (
  cons item2114682515416782749 (
  cons item2115002000052090949 (
  cons item2115125760489491857 (
  cons item2115840041953851091 (
  cons item2116235714203223183 (
  cons item2116548548595314507 (
  cons item2116687734307101323 (
  cons item2117452882768823891 (
  cons item2117947213311746573 (
  cons item2118253987844360599 (
  cons item2119311600282292873 (
  cons item2121604315558680341 (
  cons item2122049402551771571 (
  cons item2122476485703720959 (
  cons item2122823419313390923 (
  cons item2122871506621917437 (
  cons item2123181819984941221 (
  cons item2123568930799893271 (
  cons item2123925989227301821 (nil))))))))))))))))))))))))
end Sieve.Check15b129
