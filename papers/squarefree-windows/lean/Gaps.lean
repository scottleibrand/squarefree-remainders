import CertBound

-- Lucas certificates and factorizations for all gaps 1 through 65.
namespace ShiftCertificates
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr397 : Nat.Prime 397 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr631 : Nat.Prime 631 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr1039 : Nat.Prime 1039 := by norm_num
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr1321 : Nat.Prime 1321 := by norm_num
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr2113 : Nat.Prime 2113 := by norm_num
theorem pr2143 : Nat.Prime 2143 := by norm_num
theorem pr2179 : Nat.Prime 2179 := by norm_num
theorem pr2351 : Nat.Prime 2351 := by norm_num
theorem pr2713 : Nat.Prime 2713 := by norm_num
theorem pr2731 : Nat.Prime 2731 := by norm_num
theorem pr3191 : Nat.Prime 3191 := by norm_num
theorem pr4051 : Nat.Prime 4051 := by norm_num
theorem pr4513 : Nat.Prime 4513 := by norm_num

theorem pr5419 : Nat.Prime 5419 := by norm_num
theorem pr6361 : Nat.Prime 6361 := by norm_num
theorem pr8191 : Nat.Prime 8191 := by norm_num
theorem pr8501 : Nat.Prime 8501 := by norm_num
theorem pr9719 : Nat.Prime 9719 := by norm_num
theorem pr10639 : Nat.Prime 10639 :=
  lucas 6 [2, 3, 3, 3, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11119 : Nat.Prime 11119 :=
  lucas 3 [2, 3, 17, 109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13367 : Nat.Prime 13367 :=
  lucas 5 [2, 41, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17449 : Nat.Prime 17449 :=
  lucas 14 [2, 2, 2, 3, 727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23311 : Nat.Prime 23311 :=
  lucas 3 [2, 3, 3, 5, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32377 : Nat.Prime 32377 :=
  lucas 5 [2, 2, 2, 3, 19, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr19, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43691 : Nat.Prime 43691 :=
  lucas 6 [2, 5, 17, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr17, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61681 : Nat.Prime 61681 :=
  lucas 29 [2, 2, 2, 2, 3, 5, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65537 : Nat.Prime 65537 :=
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69431 : Nat.Prime 69431 :=
  lucas 13 [2, 5, 53, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr87211 : Nat.Prime 87211 :=
  lucas 13 [2, 3, 3, 3, 5, 17, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr17, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr92737 : Nat.Prime 92737 :=
  lucas 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr121369 : Nat.Prime 121369 :=
  lucas 7 [2, 2, 2, 3, 13, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr122921 : Nat.Prime 122921 :=
  lucas 3 [2, 2, 2, 5, 7, 439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131071 : Nat.Prime 131071 :=
  lucas 3 [2, 3, 5, 17, 257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr174763 : Nat.Prime 174763 :=
  lucas 17 [2, 3, 3, 7, 19, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr19, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr178481 : Nat.Prime 178481 :=
  lucas 3 [2, 2, 2, 2, 5, 23, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr23, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179951 : Nat.Prime 179951 :=
  lucas 7 [2, 5, 5, 59, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr59, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr201961 : Nat.Prime 201961 :=
  lucas 13 [2, 2, 2, 3, 3, 3, 5, 11, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr5, pr11, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr262657 : Nat.Prime 262657 :=
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr524287 : Nat.Prime 524287 :=
  lucas 3 [2, 3, 3, 3, 7, 19, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr19, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr599479 : Nat.Prime 599479 :=
  lucas 6 [2, 3, 11, 31, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr31, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr649657 : Nat.Prime 649657 :=
  lucas 5 [2, 2, 2, 3, 3, 7, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr7, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1212847 : Nat.Prime 1212847 :=
  lucas 5 [2, 3, 19, 10639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr10639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2099863 : Nat.Prime 2099863 :=
  lucas 3 [2, 3, 3, 43, 2713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr2713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2796203 : Nat.Prime 2796203 :=
  lucas 5 [2, 23, 89, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr89, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3033169 : Nat.Prime 3033169 :=
  lucas 7 [2, 2, 2, 2, 3, 29, 2179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr29, pr2179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6700417 : Nat.Prime 6700417 :=
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr17449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8060489 : Nat.Prime 8060489 :=
  lucas 3 [2, 2, 2, 23, 71, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr71, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8620289 : Nat.Prime 8620289 :=
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 151, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr151, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13264529 : Nat.Prime 13264529 :=
  lucas 3 [2, 2, 2, 2, 31, 47, 569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr47, pr569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15790321 : Nat.Prime 15790321 :=
  lucas 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr7, pr13, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20394401 : Nat.Prime 20394401 :=
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr13, pr37, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr164511353 : Nat.Prime 164511353 :=
  lucas 3 [2, 2, 2, 41, 59, 8501] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr41, pr59, pr8501, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr616318177 : Nat.Prime 616318177 :=
  lucas 5 [2, 2, 2, 2, 2, 3, 37, 167, 1039] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr37, pr167, pr1039, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr715827883 : Nat.Prime 715827883 :=
  lucas 5 [2, 3, 7, 11, 31, 151, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr31, pr151, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2147483647 : Nat.Prime 2147483647 :=
  lucas 7 [2, 3, 3, 7, 11, 31, 151, 331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr11, pr31, pr151, pr331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2534364967 : Nat.Prime 2534364967 :=
  lucas 3 [2, 3, 7, 7, 8620289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr8620289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3203431780337 : Nat.Prime 3203431780337 :=
  lucas 3 [2, 2, 2, 2, 59, 421, 8060489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr59, pr421, pr8060489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4432676798593 : Nat.Prime 4432676798593 :=
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr7, pr43, pr337, pr5419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr145295143558111 : Nat.Prime 145295143558111 :=
  lucas 7 [2, 3, 3, 5, 7, 7, 13, 2534364967] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr7, pr13, pr2534364967, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2305843009213693951 : Nat.Prime 2305843009213693951 :=
  lucas 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr7, pr11, pr13, pr31, pr41, pr61, pr151, pr331, pr1321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem row1 : Checked 1 :=
  check 1 [] trivial (by decide +kernel)
theorem row2 : Checked 2 :=
  check 1 [3] ⟨pr3, trivial⟩ (by decide +kernel)
theorem row3 : Checked 3 :=
  check 1 [7] ⟨pr7, trivial⟩ (by decide +kernel)
theorem row4 : Checked 4 :=
  check 1 [3, 5] ⟨pr3, pr5, trivial⟩ (by decide +kernel)
theorem row5 : Checked 5 :=
  check 1 [31] ⟨pr31, trivial⟩ (by decide +kernel)
theorem row6 : Checked 6 :=
  check 9 [7] ⟨pr7, trivial⟩ (by decide +kernel)
theorem row7 : Checked 7 :=
  check 1 [127] ⟨pr127, trivial⟩ (by decide +kernel)
theorem row8 : Checked 8 :=
  check 1 [3, 5, 17] ⟨pr3, pr5, pr17, trivial⟩ (by decide +kernel)
theorem row9 : Checked 9 :=
  check 1 [7, 73] ⟨pr7, pr73, trivial⟩ (by decide +kernel)
theorem row10 : Checked 10 :=
  check 1 [3, 11, 31] ⟨pr3, pr11, pr31, trivial⟩ (by decide +kernel)
theorem row11 : Checked 11 :=
  check 1 [23, 89] ⟨pr23, pr89, trivial⟩ (by decide +kernel)
theorem row12 : Checked 12 :=
  check 9 [5, 7, 13] ⟨pr5, pr7, pr13, trivial⟩ (by decide +kernel)
theorem row13 : Checked 13 :=
  check 1 [8191] ⟨pr8191, trivial⟩ (by decide +kernel)
theorem row14 : Checked 14 :=
  check 1 [3, 43, 127] ⟨pr3, pr43, pr127, trivial⟩ (by decide +kernel)
theorem row15 : Checked 15 :=
  check 1 [7, 31, 151] ⟨pr7, pr31, pr151, trivial⟩ (by decide +kernel)
theorem row16 : Checked 16 :=
  check 1 [3, 5, 17, 257] ⟨pr3, pr5, pr17, pr257, trivial⟩ (by decide +kernel)
theorem row17 : Checked 17 :=
  check 1 [131071] ⟨pr131071, trivial⟩ (by decide +kernel)
theorem row18 : Checked 18 :=
  check 27 [7, 19, 73] ⟨pr7, pr19, pr73, trivial⟩ (by decide +kernel)
theorem row19 : Checked 19 :=
  check 1 [524287] ⟨pr524287, trivial⟩ (by decide +kernel)
theorem row20 : Checked 20 :=
  check 25 [3, 11, 31, 41] ⟨pr3, pr11, pr31, pr41, trivial⟩ (by decide +kernel)
theorem row21 : Checked 21 :=
  check 49 [127, 337] ⟨pr127, pr337, trivial⟩ (by decide +kernel)
theorem row22 : Checked 22 :=
  check 1 [3, 23, 89, 683] ⟨pr3, pr23, pr89, pr683, trivial⟩ (by decide +kernel)
theorem row23 : Checked 23 :=
  check 1 [47, 178481] ⟨pr47, pr178481, trivial⟩ (by decide +kernel)
theorem row24 : Checked 24 :=
  check 9 [5, 7, 13, 17, 241] ⟨pr5, pr7, pr13, pr17, pr241, trivial⟩ (by decide +kernel)
theorem row25 : Checked 25 :=
  check 1 [31, 601, 1801] ⟨pr31, pr601, pr1801, trivial⟩ (by decide +kernel)
theorem row26 : Checked 26 :=
  check 1 [3, 2731, 8191] ⟨pr3, pr2731, pr8191, trivial⟩ (by decide +kernel)
theorem row27 : Checked 27 :=
  check 1 [7, 73, 262657] ⟨pr7, pr73, pr262657, trivial⟩ (by decide +kernel)
theorem row28 : Checked 28 :=
  check 1 [3, 5, 29, 43, 113, 127] ⟨pr3, pr5, pr29, pr43, pr113, pr127, trivial⟩ (by decide +kernel)
theorem row29 : Checked 29 :=
  check 1 [233, 1103, 2089] ⟨pr233, pr1103, pr2089, trivial⟩ (by decide +kernel)
theorem row30 : Checked 30 :=
  check 9 [7, 11, 31, 151, 331] ⟨pr7, pr11, pr31, pr151, pr331, trivial⟩ (by decide +kernel)
theorem row31 : Checked 31 :=
  check 1 [2147483647] ⟨pr2147483647, trivial⟩ (by decide +kernel)
theorem row32 : Checked 32 :=
  check 1 [3, 5, 17, 257, 65537] ⟨pr3, pr5, pr17, pr257, pr65537, trivial⟩ (by decide +kernel)
theorem row33 : Checked 33 :=
  check 1 [7, 23, 89, 599479] ⟨pr7, pr23, pr89, pr599479, trivial⟩ (by decide +kernel)
theorem row34 : Checked 34 :=
  check 1 [3, 43691, 131071] ⟨pr3, pr43691, pr131071, trivial⟩ (by decide +kernel)
theorem row35 : Checked 35 :=
  check 1 [31, 71, 127, 122921] ⟨pr31, pr71, pr127, pr122921, trivial⟩ (by decide +kernel)
theorem row36 : Checked 36 :=
  check 27 [5, 7, 13, 19, 37, 73, 109] ⟨pr5, pr7, pr13, pr19, pr37, pr73, pr109, trivial⟩ (by decide +kernel)
theorem row37 : Checked 37 :=
  check 1 [223, 616318177] ⟨pr223, pr616318177, trivial⟩ (by decide +kernel)
theorem row38 : Checked 38 :=
  check 1 [3, 174763, 524287] ⟨pr3, pr174763, pr524287, trivial⟩ (by decide +kernel)
theorem row39 : Checked 39 :=
  check 1 [7, 79, 8191, 121369] ⟨pr7, pr79, pr8191, pr121369, trivial⟩ (by decide +kernel)
theorem row40 : Checked 40 :=
  check 25 [3, 11, 17, 31, 41, 61681] ⟨pr3, pr11, pr17, pr31, pr41, pr61681, trivial⟩ (by decide +kernel)
theorem row41 : Checked 41 :=
  check 1 [13367, 164511353] ⟨pr13367, pr164511353, trivial⟩ (by decide +kernel)
theorem row42 : Checked 42 :=
  check 441 [43, 127, 337, 5419] ⟨pr43, pr127, pr337, pr5419, trivial⟩ (by decide +kernel)
theorem row43 : Checked 43 :=
  check 1 [431, 9719, 2099863] ⟨pr431, pr9719, pr2099863, trivial⟩ (by decide +kernel)
theorem row44 : Checked 44 :=
  check 1 [3, 5, 23, 89, 397, 683, 2113] ⟨pr3, pr5, pr23, pr89, pr397, pr683, pr2113, trivial⟩ (by decide +kernel)
theorem row45 : Checked 45 :=
  check 1 [7, 31, 73, 151, 631, 23311] ⟨pr7, pr31, pr73, pr151, pr631, pr23311, trivial⟩ (by decide +kernel)
theorem row46 : Checked 46 :=
  check 1 [3, 47, 178481, 2796203] ⟨pr3, pr47, pr178481, pr2796203, trivial⟩ (by decide +kernel)
theorem row47 : Checked 47 :=
  check 1 [2351, 4513, 13264529] ⟨pr2351, pr4513, pr13264529, trivial⟩ (by decide +kernel)
theorem row48 : Checked 48 :=
  check 9 [5, 7, 13, 17, 97, 241, 257, 673] ⟨pr5, pr7, pr13, pr17, pr97, pr241, pr257, pr673, trivial⟩ (by decide +kernel)
theorem row49 : Checked 49 :=
  check 1 [127, 4432676798593] ⟨pr127, pr4432676798593, trivial⟩ (by decide +kernel)
theorem row50 : Checked 50 :=
  check 1 [3, 11, 31, 251, 601, 1801, 4051] ⟨pr3, pr11, pr31, pr251, pr601, pr1801, pr4051, trivial⟩ (by decide +kernel)
theorem row51 : Checked 51 :=
  check 1 [7, 103, 2143, 11119, 131071] ⟨pr7, pr103, pr2143, pr11119, pr131071, trivial⟩ (by decide +kernel)
theorem row52 : Checked 52 :=
  check 1 [3, 5, 53, 157, 1613, 2731, 8191] ⟨pr3, pr5, pr53, pr157, pr1613, pr2731, pr8191, trivial⟩ (by decide +kernel)
theorem row53 : Checked 53 :=
  check 1 [6361, 69431, 20394401] ⟨pr6361, pr69431, pr20394401, trivial⟩ (by decide +kernel)
theorem row54 : Checked 54 :=
  check 81 [7, 19, 73, 87211, 262657] ⟨pr7, pr19, pr73, pr87211, pr262657, trivial⟩ (by decide +kernel)
theorem row55 : Checked 55 :=
  check 1 [23, 31, 89, 881, 3191, 201961] ⟨pr23, pr31, pr89, pr881, pr3191, pr201961, trivial⟩ (by decide +kernel)
theorem row56 : Checked 56 :=
  check 1 [3, 5, 17, 29, 43, 113, 127, 15790321] ⟨pr3, pr5, pr17, pr29, pr43, pr113, pr127, pr15790321, trivial⟩ (by decide +kernel)
theorem row57 : Checked 57 :=
  check 1 [7, 32377, 524287, 1212847] ⟨pr7, pr32377, pr524287, pr1212847, trivial⟩ (by decide +kernel)
theorem row58 : Checked 58 :=
  check 1 [3, 59, 233, 1103, 2089, 3033169] ⟨pr3, pr59, pr233, pr1103, pr2089, pr3033169, trivial⟩ (by decide +kernel)
theorem row59 : Checked 59 :=
  check 1 [179951, 3203431780337] ⟨pr179951, pr3203431780337, trivial⟩ (by decide +kernel)
theorem row60 : Checked 60 :=
  check 225 [7, 11, 13, 31, 41, 61, 151, 331, 1321] ⟨pr7, pr11, pr13, pr31, pr41, pr61, pr151, pr331, pr1321, trivial⟩ (by decide +kernel)
theorem row61 : Checked 61 :=
  check 1 [2305843009213693951] ⟨pr2305843009213693951, trivial⟩ (by decide +kernel)
theorem row62 : Checked 62 :=
  check 1 [3, 715827883, 2147483647] ⟨pr3, pr715827883, pr2147483647, trivial⟩ (by decide +kernel)
theorem row63 : Checked 63 :=
  check 49 [73, 127, 337, 92737, 649657] ⟨pr73, pr127, pr337, pr92737, pr649657, trivial⟩ (by decide +kernel)
theorem row64 : Checked 64 :=
  check 1 [3, 5, 17, 257, 641, 65537, 6700417] ⟨pr3, pr5, pr17, pr257, pr641, pr65537, pr6700417, trivial⟩ (by decide +kernel)
theorem row65 : Checked 65 :=
  check 1 [31, 8191, 145295143558111] ⟨pr31, pr8191, pr145295143558111, trivial⟩ (by decide +kernel)
theorem section1 : Rows 1 16 :=
  (cons row1 (cons row2 (cons row3 (cons row4 (cons row5 (cons row6 (cons row7 (cons row8 (cons row9 (cons row10 (cons row11 (cons row12 (cons row13 (cons row14 (cons row15 (cons row16 (done 17)))))))))))))))))
theorem section17 : Rows 17 16 :=
  (cons row17 (cons row18 (cons row19 (cons row20 (cons row21 (cons row22 (cons row23 (cons row24 (cons row25 (cons row26 (cons row27 (cons row28 (cons row29 (cons row30 (cons row31 (cons row32 (done 33)))))))))))))))))
theorem section33 : Rows 33 16 :=
  (cons row33 (cons row34 (cons row35 (cons row36 (cons row37 (cons row38 (cons row39 (cons row40 (cons row41 (cons row42 (cons row43 (cons row44 (cons row45 (cons row46 (cons row47 (cons row48 (done 49)))))))))))))))))
theorem section49 : Rows 49 16 :=
  (cons row49 (cons row50 (cons row51 (cons row52 (cons row53 (cons row54 (cons row55 (cons row56 (cons row57 (cons row58 (cons row59 (cons row60 (cons row61 (cons row62 (cons row63 (cons row64 (done 65)))))))))))))))))
theorem all_rows : Rows 1 65 :=
  join section1 (join section17 (join section33 (join section49 (cons row65 (done 66)))))
theorem checked65 {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ 65) : Checked d := by
  have h := all_rows (d-1) (by omega)
  rwa [show 1+(d-1) = d by omega] at h
end ShiftCertificates
