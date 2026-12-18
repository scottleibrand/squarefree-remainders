import Extra
namespace Sieve.Check15b29
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr19571 : Nat.Prime 19571 := 
  lucas 2 [2, 5, 19, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr18016637 : Nat.Prime 18016637 := 
  lucas 2 [2, 2, 11, 19, 23, 937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr19, pr23, pr937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2115621616363 : Nat.Prime 2115621616363 := 
  lucas 2 [2, 3, 19571, 18016637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19571, pr18016637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr7345438252012337 : Nat.Prime 7345438252012337 := 
  lucas 3 [2, 2, 2, 2, 7, 31, 2115621616363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr31, pr2115621616363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item639053127925073383 : Extra.Classified 639053127925073383 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 29, 7345438252012337] ⟨pr3, pr29, pr7345438252012337, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr60919 : Nat.Prime 60919 := 
  lucas 3 [2, 3, 11, 13, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2558599 : Nat.Prime 2558599 := 
  lucas 3 [2, 3, 7, 60919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr60919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25585991 : Nat.Prime 25585991 := 
  lucas 7 [2, 5, 2558599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr2558599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr31721 : Nat.Prime 31721 := 
  lucas 11 [2, 2, 2, 5, 13, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr131317 : Nat.Prime 131317 := 
  lucas 6 [2, 2, 3, 31, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr24993039343 : Nat.Prime 24993039343 := 
  lucas 5 [2, 3, 31721, 131317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31721, pr131317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item639471679692643921 : Extra.Classified 639471679692643921 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [25585991, 24993039343] ⟨pr25585991, pr24993039343, trivial⟩ (by decide +kernel)⟩
theorem pr4639 : Nat.Prime 4639 := by norm_num
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr220291 : Nat.Prime 220291 := 
  lucas 2 [2, 3, 5, 7, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr7309 : Nat.Prime 7309 := by norm_num
theorem pr511631 : Nat.Prime 511631 := 
  lucas 14 [2, 5, 7, 7309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1023263 : Nat.Prime 1023263 := 
  lucas 5 [2, 511631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr511631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr626236957 : Nat.Prime 626236957 := 
  lucas 5 [2, 2, 3, 3, 17, 1023263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr1023263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item639970301528929289 : Extra.Classified 639970301528929289 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [4639, 220291, 626236957] ⟨pr4639, pr220291, pr626236957, trivial⟩ (by decide +kernel)⟩
theorem pr1291 : Nat.Prime 1291 := by norm_num
theorem pr5903 : Nat.Prime 5903 := by norm_num
theorem pr11807 : Nat.Prime 11807 := 
  lucas 5 [2, 5903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr8677 : Nat.Prime 8677 := by norm_num
theorem pr12026323 : Nat.Prime 12026323 := 
  lucas 5 [2, 3, 3, 7, 11, 8677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr8677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13998639973 : Nat.Prime 13998639973 := 
  lucas 2 [2, 2, 3, 97, 12026323] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr97, pr12026323, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item640136961990371227 : Extra.Classified 640136961990371227 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 1291, 11807, 13998639973] ⟨pr3, pr1291, pr11807, pr13998639973, trivial⟩ (by decide +kernel)⟩
theorem pr6553 : Nat.Prime 6553 := by norm_num
theorem pr100801 : Nat.Prime 100801 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr31936780831 : Nat.Prime 31936780831 := 
  lucas 3 [2, 3, 5, 59, 179, 100801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr59, pr179, pr100801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item640192796118976549 : Extra.Classified 640192796118976549 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 19, 23, 6553, 31936780831] ⟨pr7, pr19, pr23, pr6553, pr31936780831, trivial⟩ (by decide +kernel)⟩
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr61333 : Nat.Prime 61333 := 
  lucas 2 [2, 2, 3, 19, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr735997 : Nat.Prime 735997 := 
  lucas 2 [2, 2, 3, 61333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr61333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8623 : Nat.Prime 8623 := by norm_num
theorem pr12743776279049 : Nat.Prime 12743776279049 := 
  lucas 3 [2, 2, 2, 251, 8623, 735997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr251, pr8623, pr735997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item640387501798491427 : Extra.Classified 640387501798491427 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [31, 1621, 12743776279049] ⟨pr31, pr1621, pr12743776279049, trivial⟩ (by decide +kernel)⟩
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr94837 : Nat.Prime 94837 := 
  lucas 2 [2, 2, 3, 7, 1129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr1129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr114373423 : Nat.Prime 114373423 := 
  lucas 6 [2, 3, 3, 67, 94837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr67, pr94837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr915444877693 : Nat.Prime 915444877693 := 
  lucas 7 [2, 2, 3, 23, 29, 114373423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr29, pr114373423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87882708258529 : Nat.Prime 87882708258529 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 915444877693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr915444877693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item640401295079902871 : Extra.Classified 640401295079902871 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 347, 87882708258529] ⟨pr3, pr7, pr347, pr87882708258529, trivial⟩ (by decide +kernel)⟩
theorem pr3253 : Nat.Prime 3253 := by norm_num
theorem pr16183 : Nat.Prime 16183 := 
  lucas 3 [2, 3, 3, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1901 : Nat.Prime 1901 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr393769339 : Nat.Prime 393769339 := 
  lucas 3 [2, 3, 19, 23, 79, 1901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr23, pr79, pr1901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item642608828550290207 : Extra.Classified 642608828550290207 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [31, 3253, 16183, 393769339] ⟨pr31, pr3253, pr16183, pr393769339, trivial⟩ (by decide +kernel)⟩
theorem pr14281 : Nat.Prime 14281 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr514117 : Nat.Prime 514117 := 
  lucas 5 [2, 2, 3, 3, 14281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr14281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15423511 : Nat.Prime 15423511 := 
  lucas 3 [2, 3, 5, 514117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr514117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr241817 : Nat.Prime 241817 := 
  lucas 3 [2, 2, 2, 167, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr167, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1450903 : Nat.Prime 1450903 := 
  lucas 3 [2, 3, 241817] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr241817, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8705419 : Nat.Prime 8705419 := 
  lucas 2 [2, 3, 1450903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1450903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1984835533 : Nat.Prime 1984835533 := 
  lucas 2 [2, 2, 3, 19, 8705419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr8705419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item642875786204743687 : Extra.Classified 642875786204743687 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 15423511, 1984835533] ⟨pr3, pr7, pr15423511, pr1984835533, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr162611 : Nat.Prime 162611 := 
  lucas 2 [2, 5, 7, 23, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr23, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4992833 : Nat.Prime 4992833 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 13, 17, 353] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr13, pr17, pr353, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item642931288630164949 : Extra.Classified 642931288630164949 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 13, 31, 131, 162611, 4992833] ⟨pr3, pr5, pr13, pr31, pr131, pr162611, pr4992833, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1993 : Nat.Prime 1993 := by norm_num
theorem pr252931631 : Nat.Prime 252931631 := 
  lucas 7 [2, 5, 7, 7, 7, 37, 1993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr7, pr37, pr1993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr91920181146782743 : Nat.Prime 91920181146782743 := 
  lucas 5 [2, 3, 3, 3, 13, 401, 1291, 252931631] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr13, pr401, pr1291, pr252931631, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item643441268027479457 : Extra.Classified 643441268027479457 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 91920181146782743] ⟨pr7, pr91920181146782743, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr124753 : Nat.Prime 124753 := 
  lucas 5 [2, 2, 2, 2, 3, 23, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr23, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr213826643 : Nat.Prime 213826643 := 
  lucas 2 [2, 857, 124753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr857, pr124753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9539 : Nat.Prime 9539 := by norm_num
theorem pr430113511 : Nat.Prime 430113511 := 
  lucas 6 [2, 3, 3, 3, 5, 167, 9539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr167, pr9539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item643788097162515139 : Extra.Classified 643788097162515139 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 213826643, 430113511] ⟨pr7, pr213826643, pr430113511, trivial⟩ (by decide +kernel)⟩
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr294979 : Nat.Prime 294979 := 
  lucas 2 [2, 3, 211, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr211, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43093 : Nat.Prime 43093 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172373 : Nat.Prime 172373 := 
  lucas 2 [2, 2, 43093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr715692697 : Nat.Prime 715692697 := 
  lucas 5 [2, 2, 2, 3, 173, 172373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr173, pr172373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item645376464220985723 : Extra.Classified 645376464220985723 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1019, 294979, 715692697] ⟨pr3, pr1019, pr294979, pr715692697, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr983 : Nat.Prime 983 := by norm_num
theorem pr11911712863 : Nat.Prime 11911712863 := 
  lucas 5 [2, 3, 7, 31, 41, 227, 983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr31, pr41, pr227, pr983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr645507512641704371 : Nat.Prime 645507512641704371 := 
  lucas 2 [2, 5, 7, 23, 97, 347, 11911712863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr23, pr97, pr347, pr11911712863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item645507512641704883 : Extra.Classified 645507512641704883 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [645507512641704371] ⟨pr645507512641704371, trivial⟩ (by decide +kernel)⟩
theorem pr3229 : Nat.Prime 3229 := by norm_num
theorem pr4943 : Nat.Prime 4943 := by norm_num
theorem pr947 : Nat.Prime 947 := by norm_num
theorem pr41669 : Nat.Prime 41669 := 
  lucas 2 [2, 2, 11, 947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5393 : Nat.Prime 5393 := by norm_num
theorem pr32359 : Nat.Prime 32359 := 
  lucas 3 [2, 3, 5393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr323591 : Nat.Prime 323591 := 
  lucas 7 [2, 5, 32359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr32359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item645638503816229771 : Extra.Classified 645638503816229771 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 3229, 4943, 41669, 323591] ⟨pr3, pr3229, pr4943, pr41669, pr323591, trivial⟩ (by decide +kernel)⟩
theorem pr13109 : Nat.Prime 13109 := 
  lucas 2 [2, 2, 29, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46021 : Nat.Prime 46021 := 
  lucas 2 [2, 2, 3, 5, 13, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr53527 : Nat.Prime 53527 := 
  lucas 3 [2, 3, 11, 811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4478399509807 : Nat.Prime 4478399509807 := 
  lucas 3 [2, 3, 3, 101, 46021, 53527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr101, pr46021, pr53527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item645780730914663689 : Extra.Classified 645780730914663689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [11, 13109, 4478399509807] ⟨pr11, pr13109, pr4478399509807, trivial⟩ (by decide +kernel)⟩
theorem pr1063 : Nat.Prime 1063 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr432923 : Nat.Prime 432923 := 
  lucas 2 [2, 7, 17, 17, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr17, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr865847 : Nat.Prime 865847 := 
  lucas 5 [2, 432923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr432923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607941386370137 : Nat.Prime 607941386370137 := 
  lucas 3 [2, 2, 2, 7, 13, 61, 97, 163, 865847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr13, pr61, pr97, pr163, pr865847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item646241693711463823 : Extra.Classified 646241693711463823 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [1063, 607941386370137] ⟨pr1063, pr607941386370137, trivial⟩ (by decide +kernel)⟩
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr20051 : Nat.Prime 20051 := 
  lucas 2 [2, 5, 5, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr23321 : Nat.Prime 23321 := 
  lucas 3 [2, 2, 2, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr46643 : Nat.Prime 46643 := 
  lucas 2 [2, 23321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6156877 : Nat.Prime 6156877 := 
  lucas 2 [2, 2, 3, 11, 46643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr46643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr110823787 : Nat.Prime 110823787 := 
  lucas 3 [2, 3, 3, 6156877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr6156877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item646708062123214249 : Extra.Classified 646708062123214249 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [13, 61, 367, 20051, 110823787] ⟨pr13, pr61, pr367, pr20051, pr110823787, trivial⟩ (by decide +kernel)⟩
theorem pr599 : Nat.Prime 599 := by norm_num
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr42797 : Nat.Prime 42797 := 
  lucas 2 [2, 2, 13, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr966527449 : Nat.Prime 966527449 := 
  lucas 7 [2, 2, 2, 3, 941, 42797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr941, pr42797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1080585420201593 : Nat.Prime 1080585420201593 := 
  lucas 3 [2, 2, 2, 29, 61, 79, 966527449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr61, pr79, pr966527449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item647270666700754223 : Extra.Classified 647270666700754223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [599, 1080585420201593] ⟨pr599, pr1080585420201593, trivial⟩ (by decide +kernel)⟩
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr32141 : Nat.Prime 32141 := 
  lucas 2 [2, 2, 5, 1607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr11657 : Nat.Prime 11657 := 
  lucas 3 [2, 2, 2, 31, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr93257 : Nat.Prime 93257 := 
  lucas 3 [2, 2, 2, 11657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1678627 : Nat.Prime 1678627 := 
  lucas 5 [2, 3, 3, 93257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr93257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item647607326220566041 : Extra.Classified 647607326220566041 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 19, 31, 6793, 32141, 1678627] ⟨pr3, pr19, pr31, pr6793, pr32141, pr1678627, trivial⟩ (by decide +kernel)⟩
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr577 : Nat.Prime 577 := by norm_num
theorem pr23957 : Nat.Prime 23957 := 
  lucas 2 [2, 2, 53, 113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr53, pr113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2779013 : Nat.Prime 2779013 := 
  lucas 2 [2, 2, 29, 23957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr23957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117163227 : Nat.Prime 1117163227 := 
  lucas 5 [2, 3, 67, 2779013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr67, pr2779013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7447010071183 : Nat.Prime 7447010071183 := 
  lucas 5 [2, 3, 11, 101, 1117163227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr101, pr1117163227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item648835646471962265 : Extra.Classified 648835646471962265 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [151, 577, 7447010071183] ⟨pr151, pr577, pr7447010071183, trivial⟩ (by decide +kernel)⟩
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr958537861 : Nat.Prime 958537861 := 
  lucas 2 [2, 2, 3, 5, 7, 17, 17, 53, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr17, pr17, pr53, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292258193818901 : Nat.Prime 292258193818901 := 
  lucas 2 [2, 2, 5, 5, 3049, 958537861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr3049, pr958537861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item649105448471779153 : Extra.Classified 649105448471779153 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [2221, 292258193818901] ⟨pr2221, pr292258193818901, trivial⟩ (by decide +kernel)⟩
theorem pr906949 : Nat.Prime 906949 := 
  lucas 2 [2, 2, 3, 3, 7, 59, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr59, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1427 : Nat.Prime 1427 := by norm_num
theorem pr19979 : Nat.Prime 19979 := 
  lucas 2 [2, 7, 1427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599371 : Nat.Prime 599371 := 
  lucas 10 [2, 3, 5, 19979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107886781 : Nat.Prime 107886781 := 
  lucas 10 [2, 2, 3, 3, 5, 599371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr599371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34092222797 : Nat.Prime 34092222797 := 
  lucas 2 [2, 2, 79, 107886781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr79, pr107886781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item649318054843844437 : Extra.Classified 649318054843844437 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 906949, 34092222797] ⟨pr3, pr7, pr906949, pr34092222797, trivial⟩ (by decide +kernel)⟩
theorem pr8231 : Nat.Prime 8231 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr8090057 : Nat.Prime 8090057 := 
  lucas 3 [2, 2, 2, 13, 107, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr107, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43556866889 : Nat.Prime 43556866889 := 
  lucas 3 [2, 2, 2, 673, 8090057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr673, pr8090057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr907 : Nat.Prime 907 := by norm_num
theorem pr79012156536647 : Nat.Prime 79012156536647 := 
  lucas 5 [2, 907, 43556866889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr907, pr43556866889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item650349060453142481 : Extra.Classified 650349060453142481 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [8231, 79012156536647] ⟨pr8231, pr79012156536647, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [639053127925073383, 639471679692643921, 639970301528929289, 640136961990371227, 640192796118976549, 640387501798491427, 640401295079902871, 642608828550290207, 642875786204743687, 642931288630164949, 643441268027479457, 643788097162515139, 645376464220985723, 645507512641704883, 645638503816229771, 645780730914663689, 646241693711463823, 646708062123214249, 647270666700754223, 647607326220566041, 648835646471962265, 649105448471779153, 649318054843844437, 650349060453142481]
theorem checked : Safe Extra.Classified entries :=
  cons item639053127925073383 (
  cons item639471679692643921 (
  cons item639970301528929289 (
  cons item640136961990371227 (
  cons item640192796118976549 (
  cons item640387501798491427 (
  cons item640401295079902871 (
  cons item642608828550290207 (
  cons item642875786204743687 (
  cons item642931288630164949 (
  cons item643441268027479457 (
  cons item643788097162515139 (
  cons item645376464220985723 (
  cons item645507512641704883 (
  cons item645638503816229771 (
  cons item645780730914663689 (
  cons item646241693711463823 (
  cons item646708062123214249 (
  cons item647270666700754223 (
  cons item647607326220566041 (
  cons item648835646471962265 (
  cons item649105448471779153 (
  cons item649318054843844437 (
  cons item650349060453142481 (nil))))))))))))))))))))))))
end Sieve.Check15b29
