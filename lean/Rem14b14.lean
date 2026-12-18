import Basic
namespace Sieve.Rem14b14
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr834221 : Nat.Prime 834221 := 
  lucas 2 [2, 2, 5, 53, 787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr53, pr787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr2499667 : Nat.Prime 2499667 := 
  lucas 3 [2, 3, 13, 73, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr73, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item183439530471980407 : Certify.Good 14 183439530471980407 :=
  ⟨10, by decide, by decide, by decide, success [3, 7, 59, 71, 834221, 2499667] ⟨pr3, pr7, pr59, pr71, pr834221, pr2499667, trivial⟩ (by decide +kernel)⟩
theorem pr1117 : Nat.Prime 1117 := by norm_num
theorem pr11171 : Nat.Prime 11171 := 
  lucas 2 [2, 5, 1117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22343 : Nat.Prime 22343 := 
  lucas 5 [2, 11171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44687 : Nat.Prime 44687 := 
  lucas 5 [2, 22343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr22343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr334421 : Nat.Prime 334421 := 
  lucas 2 [2, 2, 5, 23, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1403511429641 : Nat.Prime 1403511429641 := 
  lucas 3 [2, 2, 2, 5, 239, 439, 334421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr239, pr439, pr334421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item188156145769102109 : Certify.Good 14 188156145769102109 :=
  ⟨3, by decide, by decide, by decide, success [3, 44687, 1403511429641] ⟨pr3, pr44687, pr1403511429641, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr2283709 : Nat.Prime 2283709 := 
  lucas 2 [2, 2, 3, 7, 31, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr31, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr40483 : Nat.Prime 40483 := 
  lucas 2 [2, 3, 3, 13, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58295521 : Nat.Prime 58295521 := 
  lucas 23 [2, 2, 2, 2, 2, 3, 3, 5, 40483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr40483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr27515485913 : Nat.Prime 27515485913 := 
  lucas 3 [2, 2, 2, 59, 58295521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr59, pr58295521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item188512088456673983 : Certify.Good 14 188512088456673983 :=
  ⟨5, by decide, by decide, by decide, success [3, 2283709, 27515485913] ⟨pr3, pr2283709, pr27515485913, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr9029 : Nat.Prime 9029 := by norm_num
theorem pr18059 : Nat.Prime 18059 := 
  lucas 2 [2, 9029] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr9029, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr11527 : Nat.Prime 11527 := 
  lucas 5 [2, 3, 17, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr416332187 : Nat.Prime 416332187 := 
  lucas 2 [2, 11527, 18059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11527, pr18059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79606044811897 : Nat.Prime 79606044811897 := 
  lucas 5 [2, 2, 2, 3, 31, 257, 416332187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr257, pr416332187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr188984750383443479 : Nat.Prime 188984750383443479 := 
  lucas 11 [2, 1187, 79606044811897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1187, pr79606044811897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item188984750383443991 : Certify.Good 14 188984750383443991 :=
  ⟨9, by decide, by decide, by decide, success [188984750383443479] ⟨pr188984750383443479, trivial⟩ (by decide +kernel)⟩
theorem pr1553 : Nat.Prime 1553 := by norm_num
theorem pr25793 : Nat.Prime 25793 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr213641 : Nat.Prime 213641 := 
  lucas 3 [2, 2, 2, 5, 7, 7, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr7, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr427283 : Nat.Prime 427283 := 
  lucas 2 [2, 213641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr213641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item189416949437784881 : Certify.Good 14 189416949437784881 :=
  ⟨9, by decide, by decide, by decide, success [3, 7, 17, 31, 1553, 25793, 427283] ⟨pr3, pr7, pr17, pr31, pr1553, pr25793, pr427283, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr3331 : Nat.Prime 3331 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr60490961 : Nat.Prime 60490961 := 
  lucas 3 [2, 2, 2, 2, 5, 227, 3331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr227, pr3331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr82620369262631 : Nat.Prime 82620369262631 := 
  lucas 13 [2, 5, 73, 1871, 60490961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr73, pr1871, pr60490961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr94848183913500389 : Nat.Prime 94848183913500389 := 
  lucas 2 [2, 2, 7, 41, 82620369262631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr41, pr82620369262631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr189696367827000779 : Nat.Prime 189696367827000779 := 
  lucas 2 [2, 94848183913500389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr94848183913500389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item189696367827000787 : Certify.Good 14 189696367827000787 :=
  ⟨3, by decide, by decide, by decide, success [189696367827000779] ⟨pr189696367827000779, trivial⟩ (by decide +kernel)⟩
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr373 : Nat.Prime 373 := by norm_num
theorem pr8887 : Nat.Prime 8887 := by norm_num
theorem pr72926723 : Nat.Prime 72926723 := 
  lucas 5 [2, 11, 373, 8887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr373, pr8887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8741 : Nat.Prime 8741 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr433798349 : Nat.Prime 433798349 := 
  lucas 2 [2, 2, 19, 653, 8741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr653, pr8741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr867596699 : Nat.Prime 867596699 := 
  lucas 2 [2, 433798349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr433798349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item189812952431062139 : Certify.Good 14 189812952431062139 :=
  ⟨3, by decide, by decide, by decide, success [3, 72926723, 867596699] ⟨pr3, pr72926723, pr867596699, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr394380607 : Nat.Prime 394380607 := 
  lucas 3 [2, 3, 19, 43, 43, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr43, pr43, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2366283643 : Nat.Prime 2366283643 := 
  lucas 2 [2, 3, 394380607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr394380607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr487833035840881 : Nat.Prime 487833035840881 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 859, 2366283643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr859, pr2366283643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63418294659314531 : Nat.Prime 63418294659314531 := 
  lucas 2 [2, 5, 13, 487833035840881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr487833035840881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item190254883977945641 : Certify.Good 14 190254883977945641 :=
  ⟨11, by decide, by decide, by decide, success [3, 63418294659314531] ⟨pr3, pr63418294659314531, trivial⟩ (by decide +kernel)⟩
theorem pr6529 : Nat.Prime 6529 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr416851 : Nat.Prime 416851 := 
  lucas 3 [2, 3, 5, 5, 7, 397] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr7, pr397, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr364241 : Nat.Prime 364241 := 
  lucas 6 [2, 2, 2, 2, 5, 29, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr29, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11655713 : Nat.Prime 11655713 := 
  lucas 3 [2, 2, 2, 2, 2, 364241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr364241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23311427 : Nat.Prime 23311427 := 
  lucas 2 [2, 11655713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11655713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item190334550373457323 : Certify.Good 14 190334550373457323 :=
  ⟨10, by decide, by decide, by decide, success [3, 6529, 416851, 23311427] ⟨pr3, pr6529, pr416851, pr23311427, trivial⟩ (by decide +kernel)⟩
theorem pr74257 : Nat.Prime 74257 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1367 : Nat.Prime 1367 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr50363 : Nat.Prime 50363 := 
  lucas 2 [2, 13, 13, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr13, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2580907132849 : Nat.Prime 2580907132849 := 
  lucas 7 [2, 2, 2, 2, 3, 11, 71, 1367, 50363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr71, pr1367, pr50363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item191650420963968257 : Certify.Good 14 191650420963968257 :=
  ⟨6, by decide, by decide, by decide, success [74257, 2580907132849] ⟨pr74257, pr2580907132849, trivial⟩ (by decide +kernel)⟩
theorem pr3301 : Nat.Prime 3301 := by norm_num
theorem pr151847 : Nat.Prime 151847 := 
  lucas 5 [2, 23, 3301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr3301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr187861 : Nat.Prime 187861 := 
  lucas 2 [2, 2, 3, 5, 31, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181552627621 : Nat.Prime 181552627621 := 
  lucas 11 [2, 2, 3, 3, 5, 7, 13, 59, 187861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr7, pr13, pr59, pr187861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item192977552924562037 : Certify.Good 14 192977552924562037 :=
  ⟨7, by decide, by decide, by decide, success [7, 151847, 181552627621] ⟨pr7, pr151847, pr181552627621, trivial⟩ (by decide +kernel)⟩
theorem pr6899 : Nat.Prime 6899 := by norm_num
theorem pr331153 : Nat.Prime 331153 := 
  lucas 5 [2, 2, 2, 2, 3, 6899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr6899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3311531 : Nat.Prime 3311531 := 
  lucas 2 [2, 5, 331153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr331153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr5157841993741 : Nat.Prime 5157841993741 := 
  lucas 2 [2, 2, 3, 3, 5, 17, 509, 3311531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr17, pr509, pr3311531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item192990973879808021 : Certify.Good 14 192990973879808021 :=
  ⟨10, by decide, by decide, by decide, success [17, 31, 71, 5157841993741] ⟨pr17, pr31, pr71, pr5157841993741, trivial⟩ (by decide +kernel)⟩
theorem pr7177 : Nat.Prime 7177 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr9479 : Nat.Prime 9479 := by norm_num
theorem pr2635163 : Nat.Prime 2635163 := 
  lucas 2 [2, 139, 9479] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr139, pr9479, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13175815001 : Nat.Prime 13175815001 := 
  lucas 3 [2, 2, 2, 5, 5, 5, 5, 2635163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr5, pr5, pr2635163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1021 : Nat.Prime 1021 := by norm_num
theorem pr26905014232043 : Nat.Prime 26905014232043 := 
  lucas 2 [2, 1021, 13175815001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1021, pr13175815001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item193097287143380803 : Certify.Good 14 193097287143380803 :=
  ⟨13, by decide, by decide, by decide, success [7177, 26905014232043] ⟨pr7177, pr26905014232043, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr32983 : Nat.Prime 32983 := 
  lucas 3 [2, 3, 23, 239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr5087 : Nat.Prime 5087 := by norm_num
theorem pr121151993 : Nat.Prime 121151993 := 
  lucas 3 [2, 2, 2, 13, 229, 5087] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr229, pr5087, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr64782441673149229 : Nat.Prime 64782441673149229 := 
  lucas 6 [2, 2, 3, 7, 193, 32983, 121151993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr193, pr32983, pr121151993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item194347325019448199 : Certify.Good 14 194347325019448199 :=
  ⟨9, by decide, by decide, by decide, success [3, 64782441673149229] ⟨pr3, pr64782441673149229, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr43063 : Nat.Prime 43063 := 
  lucas 3 [2, 3, 7177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr16141 : Nat.Prime 16141 := 
  lucas 6 [2, 2, 3, 5, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25373653 : Nat.Prime 25373653 := 
  lucas 2 [2, 2, 3, 131, 16141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr131, pr16141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item194895488488966141 : Certify.Good 14 194895488488966141 :=
  ⟨7, by decide, by decide, by decide, success [7, 83, 307, 43063, 25373653] ⟨pr7, pr83, pr307, pr43063, pr25373653, trivial⟩ (by decide +kernel)⟩
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr136193 : Nat.Prime 136193 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4085791 : Nat.Prime 4085791 := 
  lucas 3 [2, 3, 5, 136193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr136193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr17021 : Nat.Prime 17021 := 
  lucas 2 [2, 2, 5, 23, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr23, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr26859139 : Nat.Prime 26859139 := 
  lucas 2 [2, 3, 263, 17021] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr263, pr17021, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item195667897026412091 : Certify.Good 14 195667897026412091 :=
  ⟨10, by decide, by decide, by decide, success [1783, 4085791, 26859139] ⟨pr1783, pr4085791, pr26859139, trivial⟩ (by decide +kernel)⟩
theorem pr5399 : Nat.Prime 5399 := by norm_num
theorem pr712669 : Nat.Prime 712669 := 
  lucas 7 [2, 2, 3, 11, 5399] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr5399, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr452753801 : Nat.Prime 452753801 := 
  lucas 3 [2, 2, 2, 5, 5, 29, 251, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr29, pr251, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item196502131550369317 : Certify.Good 14 196502131550369317 :=
  ⟨12, by decide, by decide, by decide, success [3, 7, 29, 712669, 452753801] ⟨pr3, pr7, pr29, pr712669, pr452753801, trivial⟩ (by decide +kernel)⟩
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr102769 : Nat.Prime 102769 := 
  lucas 11 [2, 2, 2, 2, 3, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr18427 : Nat.Prime 18427 := 
  lucas 2 [2, 3, 37, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73709 : Nat.Prime 73709 := 
  lucas 2 [2, 2, 18427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr18427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147419 : Nat.Prime 147419 := 
  lucas 2 [2, 73709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr73709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr91410099331 : Nat.Prime 91410099331 := 
  lucas 2 [2, 3, 5, 11, 1879, 147419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr1879, pr147419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item197276614461098383 : Certify.Good 14 197276614461098383 :=
  ⟨6, by decide, by decide, by decide, success [3, 7, 102769, 91410099331] ⟨pr3, pr7, pr102769, pr91410099331, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr12089977 : Nat.Prime 12089977 := 
  lucas 5 [2, 2, 2, 3, 137, 3677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr137, pr3677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr217619587 : Nat.Prime 217619587 := 
  lucas 5 [2, 3, 3, 12089977] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr12089977, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8609 : Nat.Prime 8609 := by norm_num
theorem pr7334869 : Nat.Prime 7334869 := 
  lucas 2 [2, 2, 3, 71, 8609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr71, pr8609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr909523757 : Nat.Prime 909523757 := 
  lucas 2 [2, 2, 31, 7334869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr7334869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item197930184365028487 : Certify.Good 14 197930184365028487 :=
  ⟨7, by decide, by decide, by decide, success [217619587, 909523757] ⟨pr217619587, pr909523757, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr1533127 : Nat.Prime 1533127 := 
  lucas 3 [2, 3, 7, 173, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr173, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6132509 : Nat.Prime 6132509 := 
  lucas 2 [2, 2, 1533127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1533127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10744155769 : Nat.Prime 10744155769 := 
  lucas 11 [2, 2, 2, 3, 73, 6132509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr73, pr6132509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item198517090849027031 : Certify.Good 14 198517090849027031 :=
  ⟨9, by decide, by decide, by decide, success [3, 23, 331, 809, 10744155769] ⟨pr3, pr23, pr331, pr809, pr10744155769, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1907 : Nat.Prime 1907 := by norm_num
theorem pr7079 : Nat.Prime 7079 := by norm_num
theorem pr523847 : Nat.Prime 523847 := 
  lucas 5 [2, 37, 7079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr37, pr7079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4190777 : Nat.Prime 4190777 := 
  lucas 3 [2, 2, 2, 523847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr523847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83815541 : Nat.Prime 83815541 := 
  lucas 2 [2, 2, 5, 4190777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr4190777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1279 : Nat.Prime 1279 := by norm_num
theorem pr214400153879 : Nat.Prime 214400153879 := 
  lucas 7 [2, 1279, 83815541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1279, pr83815541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item199933074695707229 : Certify.Good 14 199933074695707229 :=
  ⟨9, by decide, by decide, by decide, success [3, 163, 1907, 214400153879] ⟨pr3, pr163, pr1907, pr214400153879, trivial⟩ (by decide +kernel)⟩
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr260461 : Nat.Prime 260461 := 
  lucas 2 [2, 2, 3, 3, 5, 1447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr1447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28129789 : Nat.Prime 28129789 := 
  lucas 2 [2, 2, 3, 3, 3, 260461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr260461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5573 : Nat.Prime 5573 := by norm_num
theorem pr229618747 : Nat.Prime 229618747 := 
  lucas 2 [2, 3, 3, 3, 7, 109, 5573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr109, pr5573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item200232934010185889 : Certify.Good 14 200232934010185889 :=
  ⟨4, by decide, by decide, by decide, success [31, 28129789, 229618747] ⟨pr31, pr28129789, pr229618747, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [183439530471980407, 188156145769102109, 188512088456673983, 188984750383443991, 189416949437784881, 189696367827000787, 189812952431062139, 190254883977945641, 190334550373457323, 191650420963968257, 192977552924562037, 192990973879808021, 193097287143380803, 194347325019448199, 194895488488966141, 195667897026412091, 196502131550369317, 197276614461098383, 197930184365028487, 198517090849027031, 199933074695707229, 200232934010185889]
theorem checked : Safe (Certify.Good 14) entries :=
  cons item183439530471980407 (
  cons item188156145769102109 (
  cons item188512088456673983 (
  cons item188984750383443991 (
  cons item189416949437784881 (
  cons item189696367827000787 (
  cons item189812952431062139 (
  cons item190254883977945641 (
  cons item190334550373457323 (
  cons item191650420963968257 (
  cons item192977552924562037 (
  cons item192990973879808021 (
  cons item193097287143380803 (
  cons item194347325019448199 (
  cons item194895488488966141 (
  cons item195667897026412091 (
  cons item196502131550369317 (
  cons item197276614461098383 (
  cons item197930184365028487 (
  cons item198517090849027031 (
  cons item199933074695707229 (
  cons item200232934010185889 (nil))))))))))))))))))))))
end Sieve.Rem14b14
