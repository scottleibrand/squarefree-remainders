import Basic
namespace Sieve.Rem14b7
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr66137 : Nat.Prime 66137 := 
  lucas 3 [2, 2, 2, 7, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr1190467 : Nat.Prime 1190467 := 
  lucas 2 [2, 3, 3, 66137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr66137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr25149809 : Nat.Prime 25149809 := 
  lucas 3 [2, 2, 2, 2, 79, 101, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr79, pr101, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item94460755751383529 : Certify.Good 14 94460755751383529 :=
  ⟨6, by decide, by decide, by decide, success [5, 631, 1190467, 25149809] ⟨pr5, pr631, pr1190467, pr25149809, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11706661 : Nat.Prime 11706661 := 
  lucas 18 [2, 2, 3, 3, 3, 5, 7, 19, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr5, pr7, pr19, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr61027 : Nat.Prime 61027 := 
  lucas 2 [2, 3, 7, 1453] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1453, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr244109 : Nat.Prime 244109 := 
  lucas 2 [2, 2, 61027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr61027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr407173813 : Nat.Prime 407173813 := 
  lucas 2 [2, 2, 3, 139, 244109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr139, pr244109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1628695253 : Nat.Prime 1628695253 := 
  lucas 2 [2, 2, 407173813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr407173813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95332915995901229 : Certify.Good 14 95332915995901229 :=
  ⟨6, by decide, by decide, by decide, success [5, 11706661, 1628695253] ⟨pr5, pr11706661, pr1628695253, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr5393 : Nat.Prime 5393 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr1272749 : Nat.Prime 1272749 := 
  lucas 2 [2, 2, 59, 5393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr59, pr5393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr470153 : Nat.Prime 470153 := 
  lucas 5 [2, 2, 2, 17, 3457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr3457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143866819 : Nat.Prime 143866819 := 
  lucas 2 [2, 3, 3, 17, 470153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr470153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item95764621058070421 : Certify.Good 14 95764621058070421 :=
  ⟨3, by decide, by decide, by decide, success [523, 1272749, 143866819] ⟨pr523, pr1272749, pr143866819, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr50411 : Nat.Prime 50411 := 
  lucas 2 [2, 5, 71, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr71, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100823 : Nat.Prime 100823 := 
  lucas 5 [2, 50411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr50411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5041151 : Nat.Prime 5041151 := 
  lucas 11 [2, 5, 5, 100823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr100823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr13807151 : Nat.Prime 13807151 := 
  lucas 7 [2, 5, 5, 7, 103, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr103, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2733815899 : Nat.Prime 2733815899 := 
  lucas 2 [2, 3, 3, 11, 13807151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr13807151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item96471051271418371 : Certify.Good 14 96471051271418371 :=
  ⟨7, by decide, by decide, by decide, success [7, 5041151, 2733815899] ⟨pr7, pr5041151, pr2733815899, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr28123 : Nat.Prime 28123 := 
  lucas 2 [2, 3, 43, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1293659 : Nat.Prime 1293659 := 
  lucas 2 [2, 23, 28123] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr28123, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr6643781 : Nat.Prime 6643781 := 
  lucas 2 [2, 2, 5, 11, 13, 23, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr23, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item96957793102264823 : Certify.Good 14 96957793102264823 :=
  ⟨10, by decide, by decide, by decide, success [29, 389, 1293659, 6643781] ⟨pr29, pr389, pr1293659, pr6643781, trivial⟩ (by decide +kernel)⟩
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr5573 : Nat.Prime 5573 := by norm_num
theorem pr234067 : Nat.Prime 234067 := 
  lucas 3 [2, 3, 7, 5573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr5573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15448423 : Nat.Prime 15448423 := 
  lucas 3 [2, 3, 11, 234067] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr234067, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6991 : Nat.Prime 6991 := by norm_num
theorem pr431999700773 : Nat.Prime 431999700773 := 
  lucas 2 [2, 2, 6991, 15448423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr6991, pr15448423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97022380796907329 : Certify.Good 14 97022380796907329 :=
  ⟨5, by decide, by decide, by decide, success [3, 43, 1741, 431999700773] ⟨pr3, pr43, pr1741, pr431999700773, trivial⟩ (by decide +kernel)⟩
theorem pr44879 : Nat.Prime 44879 := 
  lucas 7 [2, 19, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13457 : Nat.Prime 13457 := 
  lucas 3 [2, 2, 2, 2, 29, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr29, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr242227 : Nat.Prime 242227 := 
  lucas 2 [2, 3, 3, 13457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr140491661 : Nat.Prime 140491661 := 
  lucas 3 [2, 2, 5, 29, 242227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr29, pr242227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19668832541 : Nat.Prime 19668832541 := 
  lucas 2 [2, 2, 5, 7, 140491661] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr140491661, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2163571579511 : Nat.Prime 2163571579511 := 
  lucas 17 [2, 5, 11, 19668832541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr19668832541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97098928916890553 : Certify.Good 14 97098928916890553 :=
  ⟨14, by decide, by decide, by decide, success [44879, 2163571579511] ⟨pr44879, pr2163571579511, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr16201682069 : Nat.Prime 16201682069 := 
  lucas 2 [2, 2, 11, 13, 29, 617, 1583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr13, pr29, pr617, pr1583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr226823548967 : Nat.Prime 226823548967 := 
  lucas 5 [2, 7, 16201682069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr16201682069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97544333115521707 : Certify.Good 14 97544333115521707 :=
  ⟨13, by decide, by decide, by decide, success [5, 7, 11, 1117, 226823548967] ⟨pr5, pr7, pr11, pr1117, pr226823548967, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr21503 : Nat.Prime 21503 := 
  lucas 5 [2, 13, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr430061 : Nat.Prime 430061 := 
  lucas 2 [2, 2, 5, 21503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr21503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr460157 : Nat.Prime 460157 := 
  lucas 2 [2, 2, 17, 67, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr67, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item97798610157896873 : Certify.Good 14 97798610157896873 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 101, 233, 430061, 460157] ⟨pr3, pr7, pr101, pr233, pr430061, pr460157, trivial⟩ (by decide +kernel)⟩
theorem pr3181 : Nat.Prime 3181 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr69401 : Nat.Prime 69401 := 
  lucas 6 [2, 2, 2, 5, 5, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr416407 : Nat.Prime 416407 := 
  lucas 3 [2, 3, 69401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr69401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr74188897 : Nat.Prime 74188897 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 727, 1063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr727, pr1063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98269920561225323 : Certify.Good 14 98269920561225323 :=
  ⟨10, by decide, by decide, by decide, success [3181, 416407, 74188897] ⟨pr3181, pr416407, pr74188897, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr4918871 : Nat.Prime 4918871 := 
  lucas 17 [2, 5, 11, 97, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr97, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2488948727 : Nat.Prime 2488948727 := 
  lucas 5 [2, 11, 23, 4918871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr4918871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item98906120786835209 : Certify.Good 14 98906120786835209 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 37, 199, 257, 2488948727] ⟨pr3, pr7, pr37, pr199, pr257, pr2488948727, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4709401 : Nat.Prime 4709401 := 
  lucas 13 [2, 2, 2, 3, 5, 5, 47, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr47, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75350417 : Nat.Prime 75350417 := 
  lucas 3 [2, 2, 2, 2, 4709401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr4709401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2074396980011 : Nat.Prime 2074396980011 := 
  lucas 2 [2, 5, 2753, 75350417] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2753, pr75350417, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66380703360353 : Nat.Prime 66380703360353 := 
  lucas 3 [2, 2, 2, 2, 2, 2074396980011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2074396980011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item101761618251421181 : Certify.Good 14 101761618251421181 :=
  ⟨5, by decide, by decide, by decide, success [3, 7, 73, 66380703360353] ⟨pr3, pr7, pr73, pr66380703360353, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr16411 : Nat.Prime 16411 := 
  lucas 3 [2, 3, 5, 547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190027 : Nat.Prime 190027 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 17, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr17, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23563349 : Nat.Prime 23563349 := 
  lucas 2 [2, 2, 31, 190027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr190027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102074769361680637 : Certify.Good 14 102074769361680637 :=
  ⟨1, by decide, by decide, by decide, success [5, 13, 31, 131, 16411, 23563349] ⟨pr5, pr13, pr31, pr131, pr16411, pr23563349, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr11131 : Nat.Prime 11131 := 
  lucas 2 [2, 3, 5, 7, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4783 : Nat.Prime 4783 := by norm_num
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr191829542557 : Nat.Prime 191829542557 := 
  lucas 2 [2, 2, 3, 1399, 2389, 4783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1399, pr2389, pr4783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr102492222633694417 : Nat.Prime 102492222633694417 := 
  lucas 7 [2, 2, 2, 2, 3, 11131, 191829542557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11131, pr191829542557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item102492222633694433 : Certify.Good 14 102492222633694433 :=
  ⟨4, by decide, by decide, by decide, success [102492222633694417] ⟨pr102492222633694417, trivial⟩ (by decide +kernel)⟩
theorem pr2393 : Nat.Prime 2393 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1508473 : Nat.Prime 1508473 := 
  lucas 15 [2, 2, 2, 3, 3, 7, 41, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr41, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6033893 : Nat.Prime 6033893 := 
  lucas 2 [2, 2, 1508473] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1508473, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337898009 : Nat.Prime 337898009 := 
  lucas 3 [2, 2, 2, 7, 6033893] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr6033893, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1244816265157 : Nat.Prime 1244816265157 := 
  lucas 2 [2, 2, 3, 307, 337898009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr307, pr337898009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104259586288224791 : Certify.Good 14 104259586288224791 :=
  ⟨8, by decide, by decide, by decide, success [5, 7, 2393, 1244816265157] ⟨pr5, pr7, pr2393, pr1244816265157, trivial⟩ (by decide +kernel)⟩
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr508349 : Nat.Prime 508349 := 
  lucas 2 [2, 2, 167, 761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr167, pr761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2161 : Nat.Prime 2161 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr1032959 : Nat.Prime 1032959 := 
  lucas 11 [2, 239, 2161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr239, pr2161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1966753937 : Nat.Prime 1966753937 := 
  lucas 3 [2, 2, 2, 2, 7, 17, 1032959] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr17, pr1032959, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item104978726697602389 : Certify.Good 14 104978726697602389 :=
  ⟨10, by decide, by decide, by decide, success [3, 5, 7, 508349, 1966753937] ⟨pr3, pr5, pr7, pr508349, pr1966753937, trivial⟩ (by decide +kernel)⟩
theorem pr9221 : Nat.Prime 9221 := by norm_num
theorem pr12391 : Nat.Prime 12391 := 
  lucas 26 [2, 3, 5, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr123863 : Nat.Prime 123863 := 
  lucas 5 [2, 17, 3643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr3643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr743179 : Nat.Prime 743179 := 
  lucas 2 [2, 3, 123863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr123863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105208084769020087 : Certify.Good 14 105208084769020087 :=
  ⟨12, by decide, by decide, by decide, success [3, 7, 59, 9221, 12391, 743179] ⟨pr3, pr7, pr59, pr9221, pr12391, pr743179, trivial⟩ (by decide +kernel)⟩
theorem pr35803 : Nat.Prime 35803 := 
  lucas 14 [2, 3, 3, 3, 3, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3511 : Nat.Prime 3511 := by norm_num
theorem pr63199 : Nat.Prime 63199 := 
  lucas 3 [2, 3, 3, 3511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3307 : Nat.Prime 3307 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr15575971 : Nat.Prime 15575971 := 
  lucas 2 [2, 3, 5, 157, 3307] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr157, pr3307, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105731893450116173 : Certify.Good 14 105731893450116173 :=
  ⟨9, by decide, by decide, by decide, success [3, 35803, 63199, 15575971] ⟨pr3, pr35803, pr63199, pr15575971, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr17491 : Nat.Prime 17491 := 
  lucas 3 [2, 3, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2623651 : Nat.Prime 2623651 := 
  lucas 2 [2, 3, 5, 5, 17491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr17491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr897288643 : Nat.Prime 897288643 := 
  lucas 2 [2, 3, 3, 19, 2623651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr2623651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8761 : Nat.Prime 8761 := by norm_num
theorem pr330168123655567 : Nat.Prime 330168123655567 := 
  lucas 6 [2, 3, 7, 8761, 897288643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr8761, pr897288643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item105983967693437023 : Certify.Good 14 105983967693437023 :=
  ⟨4, by decide, by decide, by decide, success [3, 107, 330168123655567] ⟨pr3, pr107, pr330168123655567, trivial⟩ (by decide +kernel)⟩
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr30403 : Nat.Prime 30403 := 
  lucas 5 [2, 3, 3, 3, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr498961 : Nat.Prime 498961 := 
  lucas 17 [2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 11] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr7, pr11, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2339 : Nat.Prime 2339 := by norm_num
theorem pr1408079 : Nat.Prime 1408079 := 
  lucas 7 [2, 7, 43, 2339] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr43, pr2339, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106802167547280881 : Certify.Good 14 106802167547280881 :=
  ⟨12, by decide, by decide, by decide, success [5, 30403, 498961, 1408079] ⟨pr5, pr30403, pr498961, pr1408079, trivial⟩ (by decide +kernel)⟩
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr1249 : Nat.Prime 1249 := by norm_num
theorem pr74941 : Nat.Prime 74941 := 
  lucas 6 [2, 2, 3, 5, 1249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr1249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33757 : Nat.Prime 33757 := 
  lucas 2 [2, 2, 3, 29, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8304223 : Nat.Prime 8304223 := 
  lucas 3 [2, 3, 41, 33757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr41, pr33757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item106974861133533509 : Certify.Good 14 106974861133533509 :=
  ⟨10, by decide, by decide, by decide, success [5, 31, 1109, 74941, 8304223] ⟨pr5, pr31, pr1109, pr74941, pr8304223, trivial⟩ (by decide +kernel)⟩
theorem pr44526901 : Nat.Prime 44526901 := 
  lucas 2 [2, 2, 3, 5, 5, 11, 103, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr11, pr103, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21341 : Nat.Prime 21341 := 
  lucas 2 [2, 2, 5, 11, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr128047 : Nat.Prime 128047 := 
  lucas 3 [2, 3, 21341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr21341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr802854691 : Nat.Prime 802854691 := 
  lucas 2 [2, 3, 5, 11, 19, 128047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr19, pr128047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item107245894030627837 : Certify.Good 14 107245894030627837 :=
  ⟨6, by decide, by decide, by decide, success [3, 44526901, 802854691] ⟨pr3, pr44526901, pr802854691, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [94460755751383529, 95332915995901229, 95764621058070421, 96471051271418371, 96957793102264823, 97022380796907329, 97098928916890553, 97544333115521707, 97798610157896873, 98269920561225323, 98906120786835209, 101761618251421181, 102074769361680637, 102492222633694433, 104259586288224791, 104978726697602389, 105208084769020087, 105731893450116173, 105983967693437023, 106802167547280881, 106974861133533509, 107245894030627837]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item94460755751383529 (
  cons item95332915995901229 (
  cons item95764621058070421 (
  cons item96471051271418371 (
  cons item96957793102264823 (
  cons item97022380796907329 (
  cons item97098928916890553 (
  cons item97544333115521707 (
  cons item97798610157896873 (
  cons item98269920561225323 (
  cons item98906120786835209 (
  cons item101761618251421181 (
  cons item102074769361680637 (
  cons item102492222633694433 (
  cons item104259586288224791 (
  cons item104978726697602389 (
  cons item105208084769020087 (
  cons item105731893450116173 (
  cons item105983967693437023 (
  cons item106802167547280881 (
  cons item106974861133533509 (
  cons item107245894030627837 (nil))))))))))))))))))))))
end Sieve.Rem14b7
