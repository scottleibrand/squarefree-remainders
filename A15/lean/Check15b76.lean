import Extra
namespace Sieve.Check15b76
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr35537 : Nat.Prime 35537 := 
  lucas 3 [2, 2, 2, 2, 2221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr20749 : Nat.Prime 20749 := 
  lucas 2 [2, 2, 3, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr35480791 : Nat.Prime 35480791 := 
  lucas 6 [2, 3, 3, 5, 19, 20749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr19, pr20749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12576379254697 : Nat.Prime 12576379254697 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 547, 35480791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr547, pr35480791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1340780368722502891 : Extra.Classified 1340780368722502891 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 35537, 12576379254697] ⟨pr3, pr35537, pr12576379254697, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr99223 : Nat.Prime 99223 := 
  lucas 3 [2, 3, 23, 719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1587569 : Nat.Prime 1587569 := 
  lucas 3 [2, 2, 2, 2, 99223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr99223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr103171 : Nat.Prime 103171 := 
  lucas 14 [2, 3, 5, 19, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr619027 : Nat.Prime 619027 := 
  lucas 3 [2, 3, 103171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3714163 : Nat.Prime 3714163 := 
  lucas 3 [2, 3, 619027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr619027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37265817051201041 : Nat.Prime 37265817051201041 := 
  lucas 3 [2, 2, 2, 2, 5, 79, 1587569, 3714163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr79, pr1587569, pr3714163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1341569413843237477 : Nat.Prime 1341569413843237477 := 
  lucas 2 [2, 2, 3, 3, 37265817051201041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr37265817051201041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1341569413843241573 : Extra.Classified 1341569413843241573 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [1341569413843237477] ⟨pr1341569413843237477, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr579961 : Nat.Prime 579961 := 
  lucas 33 [2, 2, 2, 3, 3, 3, 3, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr843371 : Nat.Prime 843371 := 
  lucas 2 [2, 5, 11, 11, 17, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr17, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1686743 : Nat.Prime 1686743 := 
  lucas 5 [2, 843371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr843371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1342630717317348439 : Extra.Classified 1342630717317348439 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [101, 107, 127, 579961, 1686743] ⟨pr101, pr107, pr127, pr579961, pr1686743, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr389989 : Nat.Prime 389989 := 
  lucas 2 [2, 2, 3, 3, 3, 23, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr23, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr467206823 : Nat.Prime 467206823 := 
  lucas 5 [2, 599, 389989] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr599, pr389989, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149506183361 : Nat.Prime 149506183361 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 467206823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr467206823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1343658865300701041 : Extra.Classified 1343658865300701041 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 61, 67, 733, 149506183361] ⟨pr3, pr61, pr67, pr733, pr149506183361, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr977 : Nat.Prime 977 := by norm_num
theorem pr13679 : Nat.Prime 13679 := 
  lucas 7 [2, 7, 977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr161555282341 : Nat.Prime 161555282341 := 
  lucas 2 [2, 2, 3, 5, 41, 4801, 13679] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr41, pr4801, pr13679, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27141287433289 : Nat.Prime 27141287433289 := 
  lucas 11 [2, 2, 2, 3, 7, 161555282341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr161555282341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2551281018729167 : Nat.Prime 2551281018729167 := 
  lucas 5 [2, 47, 27141287433289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr27141287433289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1344525096870271073 : Extra.Classified 1344525096870271073 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [17, 31, 2551281018729167] ⟨pr17, pr31, pr2551281018729167, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr113797 : Nat.Prime 113797 := 
  lucas 2 [2, 2, 3, 3, 29, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr29, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr89527 : Nat.Prime 89527 := 
  lucas 3 [2, 3, 43, 347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr43, pr347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr358109 : Nat.Prime 358109 := 
  lucas 2 [2, 2, 89527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3423145309333 : Nat.Prime 3423145309333 := 
  lucas 5 [2, 2, 3, 7, 113797, 358109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr113797, pr358109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14459365786622593 : Nat.Prime 14459365786622593 := 
  lucas 10 [2, 2, 2, 2, 2, 2, 2, 3, 11, 3423145309333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr3423145309333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1344721018155901157 : Extra.Classified 1344721018155901157 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 31, 14459365786622593] ⟨pr3, pr31, pr14459365786622593, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr11447 : Nat.Prime 11447 := 
  lucas 5 [2, 59, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68683 : Nat.Prime 68683 := 
  lucas 2 [2, 3, 11447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr412099 : Nat.Prime 412099 := 
  lucas 2 [2, 3, 68683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr68683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr971729443 : Nat.Prime 971729443 := 
  lucas 2 [2, 3, 3, 131, 412099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr131, pr412099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr183960044313217 : Nat.Prime 183960044313217 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 17, 29, 971729443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17, pr29, pr971729443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr1345483764106869139 : Nat.Prime 1345483764106869139 := 
  lucas 2 [2, 3, 23, 53, 183960044313217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr53, pr183960044313217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1345483764106885523 : Extra.Classified 1345483764106885523 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [1345483764106869139] ⟨pr1345483764106869139, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr17707 : Nat.Prime 17707 := 
  lucas 3 [2, 3, 13, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7789 : Nat.Prime 7789 := by norm_num
theorem pr5301816521 : Nat.Prime 5301816521 := 
  lucas 6 [2, 2, 2, 5, 7, 11, 13, 17, 7789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr13, pr17, pr7789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1345759265743869757 : Extra.Classified 1345759265743869757 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 47, 61, 17707, 5301816521] ⟨pr5, pr47, pr61, pr17707, pr5301816521, trivial⟩ (by decide +kernel)⟩
theorem pr2383 : Nat.Prime 2383 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr36899 : Nat.Prime 36899 := 
  lucas 2 [2, 19, 971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr120290741 : Nat.Prime 120290741 := 
  lucas 2 [2, 2, 5, 163, 36899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr163, pr36899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1483 : Nat.Prime 1483 := by norm_num
theorem pr97879 : Nat.Prime 97879 := 
  lucas 6 [2, 3, 11, 1483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1346750059946968177 : Nat.Prime 1346750059946968177 := 
  lucas 5 [2, 2, 2, 2, 3, 2383, 97879, 120290741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr2383, pr97879, pr120290741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1346750059946968433 : Extra.Classified 1346750059946968433 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1346750059946968177] ⟨pr1346750059946968177, trivial⟩ (by decide +kernel)⟩
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr12703 : Nat.Prime 12703 := 
  lucas 3 [2, 3, 29, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2489789 : Nat.Prime 2489789 := 
  lucas 2 [2, 2, 7, 7, 12703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr12703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr65993 : Nat.Prime 65993 := 
  lucas 3 [2, 2, 2, 73, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr73, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr923903 : Nat.Prime 923903 := 
  lucas 5 [2, 7, 65993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr65993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27717091 : Nat.Prime 27717091 := 
  lucas 3 [2, 3, 5, 923903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr923903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1347276534824607941 : Extra.Classified 1347276534824607941 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 2789, 2489789, 27717091] ⟨pr7, pr2789, pr2489789, pr27717091, trivial⟩ (by decide +kernel)⟩
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr92557 : Nat.Prime 92557 := 
  lucas 2 [2, 2, 3, 3, 3, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120324101 : Nat.Prime 120324101 := 
  lucas 3 [2, 2, 5, 5, 13, 92557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr13, pr92557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr240648203 : Nat.Prime 240648203 := 
  lucas 2 [2, 120324101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr120324101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1347426346495076377 : Nat.Prime 1347426346495076377 := 
  lucas 5 [2, 2, 2, 3, 47, 2083, 2383, 240648203] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr2083, pr2383, pr240648203, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1347426346495076633 : Extra.Classified 1347426346495076633 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1347426346495076377] ⟨pr1347426346495076377, trivial⟩ (by decide +kernel)⟩
theorem pr4507 : Nat.Prime 4507 := by norm_num
theorem pr180281 : Nat.Prime 180281 := 
  lucas 3 [2, 2, 2, 5, 4507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr4507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1889 : Nat.Prime 1889 := by norm_num
theorem pr187699 : Nat.Prime 187699 := 
  lucas 2 [2, 3, 7, 41, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr41, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr1067944993933 : Nat.Prime 1067944993933 := 
  lucas 6 [2, 2, 3, 251, 1889, 187699] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr251, pr1889, pr187699, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1347711340158646339 : Extra.Classified 1347711340158646339 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 180281, 1067944993933] ⟨pr7, pr180281, pr1067944993933, trivial⟩ (by decide +kernel)⟩
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr3231401 : Nat.Prime 3231401 := 
  lucas 3 [2, 2, 2, 5, 5, 107, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr107, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6462803 : Nat.Prime 6462803 := 
  lucas 2 [2, 3231401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3231401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2729 : Nat.Prime 2729 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr32371 : Nat.Prime 32371 := 
  lucas 2 [2, 3, 5, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr176680919 : Nat.Prime 176680919 := 
  lucas 7 [2, 2729, 32371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2729, pr32371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1348529542533385249 : Extra.Classified 1348529542533385249 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1181, 6462803, 176680919] ⟨pr1181, pr6462803, pr176680919, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr11161 : Nat.Prime 11161 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr41189 : Nat.Prime 41189 := 
  lucas 2 [2, 2, 7, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr494269 : Nat.Prime 494269 := 
  lucas 2 [2, 2, 3, 41189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1378021973 : Nat.Prime 1378021973 := 
  lucas 2 [2, 2, 17, 41, 494269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr41, pr494269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30760206481307 : Nat.Prime 30760206481307 := 
  lucas 2 [2, 11161, 1378021973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11161, pr1378021973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1348865814411793273 : Extra.Classified 1348865814411793273 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 47, 311, 30760206481307] ⟨pr3, pr47, pr311, pr30760206481307, trivial⟩ (by decide +kernel)⟩
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr913771 : Nat.Prime 913771 := 
  lucas 2 [2, 3, 3, 5, 11, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1261003981 : Nat.Prime 1261003981 := 
  lucas 2 [2, 2, 3, 5, 23, 913771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr913771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr10889 : Nat.Prime 10889 := 
  lucas 3 [2, 2, 2, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4393943151714881 : Nat.Prime 4393943151714881 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 10889, 1261003981] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr10889, pr1261003981, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1348940547576468499 : Extra.Classified 1348940547576468499 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [307, 4393943151714881] ⟨pr307, pr4393943151714881, trivial⟩ (by decide +kernel)⟩
theorem pr7937 : Nat.Prime 7937 := by norm_num
theorem pr1333417 : Nat.Prime 1333417 := 
  lucas 5 [2, 2, 2, 3, 7, 7937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1759 : Nat.Prime 1759 := by norm_num
theorem pr34914306569 : Nat.Prime 34914306569 := 
  lucas 3 [2, 2, 2, 83, 167, 179, 1759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr83, pr167, pr179, pr1759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1350104567747171933 : Extra.Classified 1350104567747171933 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [29, 1333417, 34914306569] ⟨pr29, pr1333417, pr34914306569, trivial⟩ (by decide +kernel)⟩
theorem pr12301 : Nat.Prime 12301 := 
  lucas 2 [2, 2, 3, 5, 5, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr6043 : Nat.Prime 6043 := by norm_num
theorem pr205463 : Nat.Prime 205463 := 
  lucas 5 [2, 17, 6043] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr6043, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr109794764011753 : Nat.Prime 109794764011753 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 1123, 2203, 205463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr1123, pr2203, pr205463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1350585392108573909 : Extra.Classified 1350585392108573909 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [12301, 109794764011753] ⟨pr12301, pr109794764011753, trivial⟩ (by decide +kernel)⟩
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr62003 : Nat.Prime 62003 := 
  lucas 2 [2, 29, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2604127 : Nat.Prime 2604127 := 
  lucas 3 [2, 3, 7, 62003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr62003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr371587 : Nat.Prime 371587 := 
  lucas 2 [2, 3, 17, 3643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr3643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274231207 : Nat.Prime 274231207 := 
  lucas 3 [2, 3, 3, 41, 371587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr41, pr371587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1351853561510714173 : Extra.Classified 1351853561510714173 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 631, 2604127, 274231207] ⟨pr3, pr631, pr2604127, pr274231207, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr11966641 : Nat.Prime 11966641 := 
  lucas 26 [2, 2, 2, 2, 3, 5, 7, 17, 419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr17, pr419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr2366347 : Nat.Prime 2366347 := 
  lucas 3 [2, 3, 457, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr457, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5381073079 : Nat.Prime 5381073079 := 
  lucas 6 [2, 3, 379, 2366347] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr379, pr2366347, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1352260764354310931 : Extra.Classified 1352260764354310931 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 11966641, 5381073079] ⟨pr3, pr7, pr11966641, pr5381073079, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr571267 : Nat.Prime 571267 := 
  lucas 3 [2, 3, 3, 3, 71, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr71, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25741 : Nat.Prime 25741 := 
  lucas 6 [2, 2, 3, 3, 5, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr119783 : Nat.Prime 119783 := 
  lucas 5 [2, 13, 17, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr17, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239567 : Nat.Prime 239567 := 
  lucas 5 [2, 119783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr119783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr789336850817 : Nat.Prime 789336850817 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 25741, 239567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr25741, pr239567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1352766284267026441 : Extra.Classified 1352766284267026441 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 571267, 789336850817] ⟨pr3, pr571267, pr789336850817, trivial⟩ (by decide +kernel)⟩
theorem pr2803 : Nat.Prime 2803 := by norm_num
theorem pr43788467 : Nat.Prime 43788467 := 
  lucas 2 [2, 73, 107, 2803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73, pr107, pr2803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2473 : Nat.Prime 2473 := by norm_num
theorem pr839 : Nat.Prime 839 := by norm_num
theorem pr1042039 : Nat.Prime 1042039 := 
  lucas 3 [2, 3, 3, 3, 23, 839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr23, pr839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10307849789 : Nat.Prime 10307849789 := 
  lucas 2 [2, 2, 2473, 1042039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2473, pr1042039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1354094820979750453 : Extra.Classified 1354094820979750453 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 43788467, 10307849789] ⟨pr3, pr43788467, pr10307849789, trivial⟩ (by decide +kernel)⟩
theorem pr557 : Nat.Prime 557 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr160201 : Nat.Prime 160201 := 
  lucas 7 [2, 2, 2, 3, 3, 5, 5, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6521 : Nat.Prime 6521 := by norm_num
theorem pr347432409707297 : Nat.Prime 347432409707297 := 
  lucas 3 [2, 2, 2, 2, 2, 19, 547, 6521, 160201] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr19, pr547, pr6521, pr160201, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1354638965448755099 : Extra.Classified 1354638965448755099 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 557, 347432409707297] ⟨pr7, pr557, pr347432409707297, trivial⟩ (by decide +kernel)⟩
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr458057 : Nat.Prime 458057 := 
  lucas 3 [2, 2, 2, 31, 1847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr1847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22902851 : Nat.Prime 22902851 := 
  lucas 2 [2, 5, 5, 458057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr458057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr24889 : Nat.Prime 24889 := 
  lucas 11 [2, 2, 2, 3, 17, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr237540617 : Nat.Prime 237540617 := 
  lucas 3 [2, 2, 2, 1193, 24889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1193, pr24889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1354648982042169731 : Extra.Classified 1354648982042169731 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 83, 22902851, 237540617] ⟨pr3, pr83, pr22902851, pr237540617, trivial⟩ (by decide +kernel)⟩
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1669 : Nat.Prime 1669 := by norm_num
theorem pr28640041 : Nat.Prime 28640041 := 
  lucas 7 [2, 2, 2, 3, 5, 11, 13, 1669] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr13, pr1669, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13487053547557 : Nat.Prime 13487053547557 := 
  lucas 13 [2, 2, 3, 3, 103, 127, 28640041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr103, pr127, pr28640041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3884271421696417 : Nat.Prime 3884271421696417 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 13487053547557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr13487053547557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1355610726172049537 : Extra.Classified 1355610726172049537 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [349, 3884271421696417] ⟨pr349, pr3884271421696417, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1340780368722502891, 1341569413843241573, 1342630717317348439, 1343658865300701041, 1344525096870271073, 1344721018155901157, 1345483764106885523, 1345759265743869757, 1346750059946968433, 1347276534824607941, 1347426346495076633, 1347711340158646339, 1348529542533385249, 1348865814411793273, 1348940547576468499, 1350104567747171933, 1350585392108573909, 1351853561510714173, 1352260764354310931, 1352766284267026441, 1354094820979750453, 1354638965448755099, 1354648982042169731, 1355610726172049537]
theorem checked : Safe Extra.Classified entries :=
  cons item1340780368722502891 (
  cons item1341569413843241573 (
  cons item1342630717317348439 (
  cons item1343658865300701041 (
  cons item1344525096870271073 (
  cons item1344721018155901157 (
  cons item1345483764106885523 (
  cons item1345759265743869757 (
  cons item1346750059946968433 (
  cons item1347276534824607941 (
  cons item1347426346495076633 (
  cons item1347711340158646339 (
  cons item1348529542533385249 (
  cons item1348865814411793273 (
  cons item1348940547576468499 (
  cons item1350104567747171933 (
  cons item1350585392108573909 (
  cons item1351853561510714173 (
  cons item1352260764354310931 (
  cons item1352766284267026441 (
  cons item1354094820979750453 (
  cons item1354638965448755099 (
  cons item1354648982042169731 (
  cons item1355610726172049537 (nil))))))))))))))))))))))))
end Sieve.Check15b76
