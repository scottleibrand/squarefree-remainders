import Extra
namespace Sieve.Check15b123
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr4005821 : Nat.Prime 4005821 := 
  lucas 2 [2, 2, 5, 7, 13, 31, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr13, pr31, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr224325977 : Nat.Prime 224325977 := 
  lucas 3 [2, 2, 2, 7, 4005821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr4005821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1033 : Nat.Prime 1033 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr3008881081 : Nat.Prime 3008881081 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 3, 5, 29, 31, 1033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr29, pr31, pr1033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2024910564516423427 : Extra.Classified 2024910564516423427 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 224325977, 3008881081] ⟨pr3, pr224325977, pr3008881081, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr57559 : Nat.Prime 57559 := 
  lucas 6 [2, 3, 53, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr53, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28813 : Nat.Prime 28813 := 
  lucas 2 [2, 2, 3, 7, 7, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1325399 : Nat.Prime 1325399 := 
  lucas 11 [2, 23, 28813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr28813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr157999 : Nat.Prime 157999 := 
  lucas 3 [2, 3, 17, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1675293732809 : Nat.Prime 1675293732809 := 
  lucas 3 [2, 2, 2, 157999, 1325399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr157999, pr1325399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2024992871301817867 : Extra.Classified 2024992871301817867 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 57559, 1675293732809] ⟨pr3, pr7, pr57559, pr1675293732809, trivial⟩ (by decide +kernel)⟩
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr266821 : Nat.Prime 266821 := 
  lucas 2 [2, 2, 3, 5, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr28751 : Nat.Prime 28751 := 
  lucas 14 [2, 5, 5, 5, 5, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr5, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172507 : Nat.Prime 172507 := 
  lucas 2 [2, 3, 28751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr28751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6470737571 : Nat.Prime 6470737571 := 
  lucas 6 [2, 5, 11, 11, 31, 172507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr31, pr172507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2025218129243492891 : Extra.Classified 2025218129243492891 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 17, 23, 266821, 6470737571] ⟨pr3, pr17, pr23, pr266821, pr6470737571, trivial⟩ (by decide +kernel)⟩
theorem pr7459 : Nat.Prime 7459 := by norm_num
theorem pr252218627 : Nat.Prime 252218627 := 
  lucas 2 [2, 11, 29, 53, 7459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr29, pr53, pr7459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr29927 : Nat.Prime 29927 := 
  lucas 5 [2, 13, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2678705917 : Nat.Prime 2678705917 := 
  lucas 2 [2, 2, 3, 7459, 29927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7459, pr29927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2026858585567547909 : Extra.Classified 2026858585567547909 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 252218627, 2678705917] ⟨pr3, pr252218627, pr2678705917, trivial⟩ (by decide +kernel)⟩
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2007721 : Nat.Prime 2007721 := 
  lucas 23 [2, 2, 2, 3, 3, 3, 5, 11, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr11, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr2609899 : Nat.Prime 2609899 := 
  lucas 2 [2, 3, 251, 1733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr251, pr1733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr96572260626198971 : Nat.Prime 96572260626198971 := 
  lucas 2 [2, 5, 19, 97, 2007721, 2609899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr97, pr2007721, pr2609899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2028017473150180439 : Extra.Classified 2028017473150180439 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 96572260626198971] ⟨pr3, pr7, pr96572260626198971, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr21673 : Nat.Prime 21673 := 
  lucas 10 [2, 2, 2, 3, 3, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr51637 : Nat.Prime 51637 := 
  lucas 5 [2, 2, 3, 13, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr309823 : Nat.Prime 309823 := 
  lucas 5 [2, 3, 51637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr51637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25405487 : Nat.Prime 25405487 := 
  lucas 5 [2, 41, 309823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr309823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2028263265505188779 : Extra.Classified 2028263265505188779 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 17, 41, 151, 21673, 25405487] ⟨pr5, pr7, pr17, pr41, pr151, pr21673, pr25405487, trivial⟩ (by decide +kernel)⟩
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr71339 : Nat.Prime 71339 := 
  lucas 2 [2, 53, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr423259 : Nat.Prime 423259 := 
  lucas 2 [2, 3, 11, 11, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr11, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr400619722609 : Nat.Prime 400619722609 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 3, 7, 313, 423259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr7, pr313, pr423259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2029166537775445037 : Extra.Classified 2029166537775445037 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [71, 71339, 400619722609] ⟨pr71, pr71339, pr400619722609, trivial⟩ (by decide +kernel)⟩
theorem pr6547 : Nat.Prime 6547 := by norm_num
theorem pr6619 : Nat.Prime 6619 := by norm_num
theorem pr4924537 : Nat.Prime 4924537 := 
  lucas 5 [2, 2, 2, 3, 31, 6619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr6619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1999362023 : Nat.Prime 1999362023 := 
  lucas 5 [2, 7, 29, 4924537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr4924537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr971689943179 : Nat.Prime 971689943179 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 1999362023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr1999362023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2029367644499755631 : Extra.Classified 2029367644499755631 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [11, 29, 6547, 971689943179] ⟨pr11, pr29, pr6547, pr971689943179, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr85447 : Nat.Prime 85447 := 
  lucas 3 [2, 3, 3, 47, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr47, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr2664829 : Nat.Prime 2664829 := 
  lucas 2 [2, 2, 3, 3, 79, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr79, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20929566967 : Nat.Prime 20929566967 := 
  lucas 3 [2, 3, 7, 11, 17, 2664829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr17, pr2664829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2029798484294197871 : Extra.Classified 2029798484294197871 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 227, 85447, 20929566967] ⟨pr5, pr227, pr85447, pr20929566967, trivial⟩ (by decide +kernel)⟩
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr11809561 : Nat.Prime 11809561 := 
  lucas 53 [2, 2, 2, 3, 5, 7, 17, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr17, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1217 : Nat.Prime 1217 := by norm_num
theorem pr1292994349 : Nat.Prime 1292994349 := 
  lucas 2 [2, 2, 3, 29, 43, 71, 1217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr43, pr71, pr1217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2030869519743714941 : Extra.Classified 2030869519743714941 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 19, 11809561, 1292994349] ⟨pr7, pr19, pr11809561, pr1292994349, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr2719 : Nat.Prime 2719 := by norm_num
theorem pr13077751 : Nat.Prime 13077751 := 
  lucas 11 [2, 3, 5, 5, 5, 7, 47, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr7, pr47, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr366177029 : Nat.Prime 366177029 := 
  lucas 2 [2, 2, 7, 13077751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13077751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2031993164819047783 : Extra.Classified 2031993164819047783 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [17, 271, 443, 2719, 366177029] ⟨pr17, pr271, pr443, pr2719, pr366177029, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr19471 : Nat.Prime 19471 := 
  lucas 11 [2, 3, 5, 11, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr955963 : Nat.Prime 955963 := 
  lucas 3 [2, 3, 3, 3, 3, 3, 7, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr7, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46441 : Nat.Prime 46441 := 
  lucas 7 [2, 2, 2, 3, 3, 3, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5201393 : Nat.Prime 5201393 := 
  lucas 3 [2, 2, 2, 2, 7, 46441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr46441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2033144770912793353 : Extra.Classified 2033144770912793353 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [3, 7, 19471, 955963, 5201393] ⟨pr3, pr7, pr19471, pr955963, pr5201393, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr9649 : Nat.Prime 9649 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr76649 : Nat.Prime 76649 := 
  lucas 6 [2, 2, 2, 11, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6871 : Nat.Prime 6871 := by norm_num
theorem pr109937 : Nat.Prime 109937 := 
  lucas 3 [2, 2, 2, 2, 6871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr6871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2033428975477039289 : Extra.Classified 2033428975477039289 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [89, 281, 9649, 76649, 109937] ⟨pr89, pr281, pr9649, pr76649, pr109937, trivial⟩ (by decide +kernel)⟩
theorem pr224993 : Nat.Prime 224993 := 
  lucas 5 [2, 2, 2, 2, 2, 79, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr79, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6949 : Nat.Prime 6949 := by norm_num
theorem pr784889551 : Nat.Prime 784889551 := 
  lucas 3 [2, 3, 3, 5, 5, 251, 6949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr251, pr6949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406874084539721473 : Nat.Prime 406874084539721473 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 224993, 784889551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr224993, pr784889551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2034370422698607877 : Extra.Classified 2034370422698607877 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 406874084539721473] ⟨pr5, pr406874084539721473, trivial⟩ (by decide +kernel)⟩
theorem pr8147 : Nat.Prime 8147 := by norm_num
theorem pr3584681 : Nat.Prime 3584681 := 
  lucas 3 [2, 2, 2, 5, 11, 8147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr8147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr1016053 : Nat.Prime 1016053 := 
  lucas 2 [2, 2, 3, 227, 373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr227, pr373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5732863541562383 : Nat.Prime 5732863541562383 := 
  lucas 5 [2, 787, 1016053, 3584681] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr787, pr1016053, pr3584681, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2035166557254646477 : Extra.Classified 2035166557254646477 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 71, 5732863541562383] ⟨pr5, pr71, pr5732863541562383, trivial⟩ (by decide +kernel)⟩
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr2579 : Nat.Prime 2579 := by norm_num
theorem pr201163 : Nat.Prime 201163 := 
  lucas 2 [2, 3, 13, 2579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr2579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr804653 : Nat.Prime 804653 := 
  lucas 2 [2, 2, 201163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr201163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr16644403 : Nat.Prime 16644403 := 
  lucas 2 [2, 3, 3, 317, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr317, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16977291061 : Nat.Prime 16977291061 := 
  lucas 7 [2, 2, 3, 5, 17, 16644403] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr16644403, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2035463399431918373 : Extra.Classified 2035463399431918373 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [149, 804653, 16977291061] ⟨pr149, pr804653, pr16977291061, trivial⟩ (by decide +kernel)⟩
theorem pr3929 : Nat.Prime 3929 := by norm_num
theorem pr212167 : Nat.Prime 212167 := 
  lucas 6 [2, 3, 3, 3, 3929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr152335907 : Nat.Prime 152335907 := 
  lucas 2 [2, 359, 212167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr359, pr212167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19013 : Nat.Prime 19013 := 
  lucas 2 [2, 2, 7, 7, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr117193 : Nat.Prime 117193 := 
  lucas 5 [2, 2, 2, 3, 19, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2036600532943839979 : Nat.Prime 2036600532943839979 := 
  lucas 2 [2, 3, 19013, 117193, 152335907] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19013, pr117193, pr152335907, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2036600532943839983 : Extra.Classified 2036600532943839983 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [2036600532943839979] ⟨pr2036600532943839979, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr9227 : Nat.Prime 9227 := by norm_num
theorem pr32515949 : Nat.Prime 32515949 := 
  lucas 2 [2, 2, 881, 9227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr881, pr9227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr37950893 : Nat.Prime 37950893 := 
  lucas 2 [2, 2, 7, 7, 7, 139, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr139, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2037349356433846571 : Extra.Classified 2037349356433846571 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [13, 127, 32515949, 37950893] ⟨pr13, pr127, pr32515949, pr37950893, trivial⟩ (by decide +kernel)⟩
theorem pr5623 : Nat.Prime 5623 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr3781189 : Nat.Prime 3781189 := 
  lucas 19 [2, 2, 3, 3, 3, 157, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr157, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110951 : Nat.Prime 110951 := 
  lucas 11 [2, 5, 5, 7, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1997119 : Nat.Prime 1997119 := 
  lucas 3 [2, 3, 3, 110951] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr110951, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr120823750311857 : Nat.Prime 120823750311857 := 
  lucas 3 [2, 2, 2, 2, 1997119, 3781189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr1997119, pr3781189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2038175844010715749 : Extra.Classified 2038175844010715749 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 5623, 120823750311857] ⟨pr3, pr5623, pr120823750311857, trivial⟩ (by decide +kernel)⟩
theorem pr35423 : Nat.Prime 35423 := 
  lucas 5 [2, 89, 199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr2341 : Nat.Prime 2341 := by norm_num
theorem pr51503 : Nat.Prime 51503 := 
  lucas 5 [2, 11, 2341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42957210217 : Nat.Prime 42957210217 := 
  lucas 7 [2, 2, 2, 3, 23, 1511, 51503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr1511, pr51503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11512532338157 : Nat.Prime 11512532338157 := 
  lucas 2 [2, 2, 67, 42957210217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr42957210217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2039042165072677087 : Extra.Classified 2039042165072677087 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [5, 35423, 11512532338157] ⟨pr5, pr35423, pr11512532338157, trivial⟩ (by decide +kernel)⟩
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr971 : Nat.Prime 971 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr39383 : Nat.Prime 39383 := 
  lucas 5 [2, 7, 29, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr29, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6654374272717 : Nat.Prime 6654374272717 := 
  lucas 2 [2, 2, 3, 17, 853, 971, 39383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr853, pr971, pr39383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2040650377594213387 : Extra.Classified 2040650377594213387 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 17, 859, 6654374272717] ⟨pr3, pr7, pr17, pr859, pr6654374272717, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41737 : Nat.Prime 41737 := 
  lucas 5 [2, 2, 2, 3, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr166949 : Nat.Prime 166949 := 
  lucas 2 [2, 2, 41737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3338981 : Nat.Prime 3338981 := 
  lucas 2 [2, 2, 5, 166949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr166949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5479 : Nat.Prime 5479 := by norm_num
theorem pr25577 : Nat.Prime 25577 := 
  lucas 3 [2, 2, 2, 23, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr203758300883 : Nat.Prime 203758300883 := 
  lucas 2 [2, 727, 5479, 25577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr727, pr5479, pr25577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2041035285721861181 : Extra.Classified 2041035285721861181 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3338981, 203758300883] ⟨pr3, pr3338981, pr203758300883, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr241291 : Nat.Prime 241291 := 
  lucas 2 [2, 3, 3, 5, 7, 383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84934433 : Nat.Prime 84934433 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 241291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr241291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4547 : Nat.Prime 4547 := by norm_num
theorem pr15447874674041 : Nat.Prime 15447874674041 := 
  lucas 3 [2, 2, 2, 5, 4547, 84934433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr4547, pr84934433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2041699252043993231 : Extra.Classified 2041699252043993231 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 79, 239, 15447874674041] ⟨pr7, pr79, pr239, pr15447874674041, trivial⟩ (by decide +kernel)⟩
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr10250971 : Nat.Prime 10250971 := 
  lucas 10 [2, 3, 5, 191, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr191, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29133259583 : Nat.Prime 29133259583 := 
  lucas 5 [2, 7, 7, 29, 10250971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr29, pr10250971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14566629791501 : Nat.Prime 14566629791501 := 
  lucas 2 [2, 2, 5, 5, 5, 29133259583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr5, pr29133259583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5843 : Nat.Prime 5843 := by norm_num
theorem pr2042707628921768233 : Nat.Prime 2042707628921768233 := 
  lucas 5 [2, 2, 2, 3, 5843, 14566629791501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5843, pr14566629791501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2042707628921768489 : Extra.Classified 2042707628921768489 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [2042707628921768233] ⟨pr2042707628921768233, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2024910564516423427, 2024992871301817867, 2025218129243492891, 2026858585567547909, 2028017473150180439, 2028263265505188779, 2029166537775445037, 2029367644499755631, 2029798484294197871, 2030869519743714941, 2031993164819047783, 2033144770912793353, 2033428975477039289, 2034370422698607877, 2035166557254646477, 2035463399431918373, 2036600532943839983, 2037349356433846571, 2038175844010715749, 2039042165072677087, 2040650377594213387, 2041035285721861181, 2041699252043993231, 2042707628921768489]
theorem checked : Safe Extra.Classified entries :=
  cons item2024910564516423427 (
  cons item2024992871301817867 (
  cons item2025218129243492891 (
  cons item2026858585567547909 (
  cons item2028017473150180439 (
  cons item2028263265505188779 (
  cons item2029166537775445037 (
  cons item2029367644499755631 (
  cons item2029798484294197871 (
  cons item2030869519743714941 (
  cons item2031993164819047783 (
  cons item2033144770912793353 (
  cons item2033428975477039289 (
  cons item2034370422698607877 (
  cons item2035166557254646477 (
  cons item2035463399431918373 (
  cons item2036600532943839983 (
  cons item2037349356433846571 (
  cons item2038175844010715749 (
  cons item2039042165072677087 (
  cons item2040650377594213387 (
  cons item2041035285721861181 (
  cons item2041699252043993231 (
  cons item2042707628921768489 (nil))))))))))))))))))))))))
end Sieve.Check15b123
