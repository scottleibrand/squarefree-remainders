import Extra
namespace Sieve.Check15b75
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr467 : Nat.Prime 467 := by norm_num
theorem pr2068811 : Nat.Prime 2068811 := 
  lucas 6 [2, 5, 443, 467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr443, pr467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6329 : Nat.Prime 6329 := by norm_num
theorem pr12659 : Nat.Prime 12659 := 
  lucas 2 [2, 6329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr1164629 : Nat.Prime 1164629 := 
  lucas 2 [2, 2, 23, 12659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr12659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2329259 : Nat.Prime 2329259 := 
  lucas 2 [2, 1164629] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1164629, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1326079828853633389 : Extra.Classified 1326079828853633389 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [97, 2837, 2068811, 2329259] ⟨pr97, pr2837, pr2068811, pr2329259, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr20411 : Nat.Prime 20411 := 
  lucas 6 [2, 5, 13, 157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40823 : Nat.Prime 40823 := 
  lucas 5 [2, 20411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr81647 : Nat.Prime 81647 := 
  lucas 5 [2, 40823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr40823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr449 : Nat.Prime 449 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1698119 : Nat.Prime 1698119 := 
  lucas 11 [2, 31, 61, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr61, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr100919212171 : Nat.Prime 100919212171 := 
  lucas 13 [2, 3, 5, 7, 283, 1698119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr283, pr1698119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1326599897496243941 : Extra.Classified 1326599897496243941 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [7, 23, 81647, 100919212171] ⟨pr7, pr23, pr81647, pr100919212171, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr70639 : Nat.Prime 70639 := 
  lucas 3 [2, 3, 61, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5521 : Nat.Prime 5521 := by norm_num
theorem pr88337 : Nat.Prime 88337 := 
  lucas 3 [2, 2, 2, 2, 5521] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5521, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2909 : Nat.Prime 2909 := by norm_num
theorem pr52363 : Nat.Prime 52363 := 
  lucas 5 [2, 3, 3, 2909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9251180663 : Nat.Prime 9251180663 := 
  lucas 5 [2, 52363, 88337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr52363, pr88337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1327246620383777879 : Extra.Classified 1327246620383777879 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 677, 70639, 9251180663] ⟨pr3, pr677, pr70639, pr9251180663, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr6469 : Nat.Prime 6469 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr40933 : Nat.Prime 40933 := 
  lucas 2 [2, 2, 3, 3, 3, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr982393 : Nat.Prime 982393 := 
  lucas 7 [2, 2, 2, 3, 40933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr40933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15718289 : Nat.Prime 15718289 := 
  lucas 3 [2, 2, 2, 2, 982393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr982393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1327408190350621303 : Extra.Classified 1327408190350621303 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 17, 383, 401, 6469, 15718289] ⟨pr5, pr17, pr383, pr401, pr6469, pr15718289, trivial⟩ (by decide +kernel)⟩
theorem pr7867 : Nat.Prime 7867 := by norm_num
theorem pr31469 : Nat.Prime 31469 := 
  lucas 2 [2, 2, 7867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr62939 : Nat.Prime 62939 := 
  lucas 2 [2, 31469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1258781 : Nat.Prime 1258781 := 
  lucas 3 [2, 2, 5, 62939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr62939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60421489 : Nat.Prime 60421489 := 
  lucas 11 [2, 2, 2, 2, 3, 1258781] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr1258781, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr91543801 : Nat.Prime 91543801 := 
  lucas 11 [2, 2, 2, 3, 5, 5, 271, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr271, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr549262807 : Nat.Prime 549262807 := 
  lucas 3 [2, 3, 91543801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr91543801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21970512281 : Nat.Prime 21970512281 := 
  lucas 3 [2, 2, 2, 5, 549262807] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr549262807, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1327491066110806921 : Extra.Classified 1327491066110806921 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [60421489, 21970512281] ⟨pr60421489, pr21970512281, trivial⟩ (by decide +kernel)⟩
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr97241 : Nat.Prime 97241 := 
  lucas 3 [2, 2, 2, 5, 11, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6813676871 : Nat.Prime 6813676871 := 
  lucas 14 [2, 5, 7, 7, 11, 13, 97241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr7, pr11, pr13, pr97241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1327729393839166049 : Extra.Classified 1327729393839166049 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 13, 461, 929, 6813676871] ⟨pr5, pr7, pr13, pr461, pr929, pr6813676871, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr23971 : Nat.Prime 23971 := 
  lucas 10 [2, 3, 5, 17, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3164173 : Nat.Prime 3164173 := 
  lucas 2 [2, 2, 3, 11, 23971] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr23971, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5099 : Nat.Prime 5099 := by norm_num
theorem pr5751673 : Nat.Prime 5751673 := 
  lucas 5 [2, 2, 2, 3, 47, 5099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr47, pr5099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57516731 : Nat.Prime 57516731 := 
  lucas 2 [2, 5, 5751673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5751673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1150334621 : Nat.Prime 1150334621 := 
  lucas 2 [2, 2, 5, 57516731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr57516731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1328548078287703109 : Extra.Classified 1328548078287703109 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 73, 3164173, 1150334621] ⟨pr5, pr73, pr3164173, pr1150334621, trivial⟩ (by decide +kernel)⟩
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr142547 : Nat.Prime 142547 := 
  lucas 2 [2, 263, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr263, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr1291963 : Nat.Prime 1291963 := 
  lucas 3 [2, 3, 7, 19, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr19, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1328577842021093309 : Extra.Classified 1328577842021093309 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 1109, 1301, 142547, 1291963] ⟨pr5, pr1109, pr1301, pr142547, pr1291963, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr24097 : Nat.Prime 24097 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr3656773 : Nat.Prime 3656773 := 
  lucas 5 [2, 2, 3, 3, 3, 7, 7, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr7, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr189980634128518039 : Nat.Prime 189980634128518039 := 
  lucas 3 [2, 3, 13, 131, 211, 24097, 3656773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr131, pr211, pr24097, pr3656773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1329864438899626337 : Extra.Classified 1329864438899626337 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [7, 189980634128518039] ⟨pr7, pr189980634128518039, trivial⟩ (by decide +kernel)⟩
theorem pr727 : Nat.Prime 727 := by norm_num
theorem pr4363 : Nat.Prime 4363 := by norm_num
theorem pr1832461 : Nat.Prime 1832461 := 
  lucas 2 [2, 2, 3, 5, 7, 4363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr7, pr4363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr23758040111101 : Nat.Prime 23758040111101 := 
  lucas 2 [2, 2, 3, 5, 5, 23, 1879, 1832461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr23, pr1879, pr1832461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1329951327379331071 : Extra.Classified 1329951327379331071 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 11, 727, 23758040111101] ⟨pr7, pr11, pr727, pr23758040111101, trivial⟩ (by decide +kernel)⟩
theorem pr3251 : Nat.Prime 3251 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr38459 : Nat.Prime 38459 := 
  lucas 2 [2, 7, 41, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr41, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76919 : Nat.Prime 76919 := 
  lucas 13 [2, 38459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr38459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr76541 : Nat.Prime 76541 := 
  lucas 2 [2, 2, 5, 43, 89] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr43, pr89, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr842165424712877 : Nat.Prime 842165424712877 := 
  lucas 2 [2, 2, 11, 3251, 76541, 76919] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr3251, pr76541, pr76919, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1331463536471062633 : Extra.Classified 1331463536471062633 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 31, 842165424712877] ⟨pr3, pr17, pr31, pr842165424712877, trivial⟩ (by decide +kernel)⟩
theorem pr3416953 : Nat.Prime 3416953 := 
  lucas 13 [2, 2, 2, 3, 7, 11, 43, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr11, pr43, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7937 : Nat.Prime 7937 := by norm_num
theorem pr1666771 : Nat.Prime 1666771 := 
  lucas 2 [2, 3, 5, 7, 7937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr7937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr1910119567 : Nat.Prime 1910119567 := 
  lucas 3 [2, 3, 191, 1666771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr191, pr1666771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7640478269 : Nat.Prime 7640478269 := 
  lucas 2 [2, 2, 1910119567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1910119567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1331464912277416303 : Extra.Classified 1331464912277416303 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 17, 3416953, 7640478269] ⟨pr3, pr17, pr3416953, pr7640478269, trivial⟩ (by decide +kernel)⟩
theorem pr18859 : Nat.Prime 18859 := 
  lucas 2 [2, 3, 7, 449] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr449, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2383 : Nat.Prime 2383 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr25717337 : Nat.Prime 25717337 := 
  lucas 5 [2, 2, 2, 19, 71, 2383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr71, pr2383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4093 : Nat.Prime 4093 := by norm_num
theorem pr631566362047 : Nat.Prime 631566362047 := 
  lucas 3 [2, 3, 4093, 25717337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4093, pr25717337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10105061792753 : Nat.Prime 10105061792753 := 
  lucas 3 [2, 2, 2, 2, 631566362047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr631566362047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1333999522446701791 : Extra.Classified 1333999522446701791 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 18859, 10105061792753] ⟨pr7, pr18859, pr10105061792753, trivial⟩ (by decide +kernel)⟩
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr118901 : Nat.Prime 118901 := 
  lucas 2 [2, 2, 5, 5, 29, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr29, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr713407 : Nat.Prime 713407 := 
  lucas 3 [2, 3, 118901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr118901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1328734805641 : Nat.Prime 1328734805641 := 
  lucas 7 [2, 2, 2, 3, 5, 11, 17, 83, 713407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr11, pr17, pr83, pr713407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr190620295217257861 : Nat.Prime 190620295217257861 := 
  lucas 10 [2, 2, 3, 3, 5, 797, 1328734805641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr797, pr1328734805641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1334342066520805031 : Extra.Classified 1334342066520805031 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 190620295217257861] ⟨pr7, pr190620295217257861, trivial⟩ (by decide +kernel)⟩
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr2753 : Nat.Prime 2753 := by norm_num
theorem pr148663 : Nat.Prime 148663 := 
  lucas 3 [2, 3, 3, 3, 2753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr2753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr594653 : Nat.Prime 594653 := 
  lucas 2 [2, 2, 148663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr148663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10141 : Nat.Prime 10141 := 
  lucas 2 [2, 2, 3, 5, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr486769 : Nat.Prime 486769 := 
  lucas 7 [2, 2, 2, 2, 3, 10141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr10141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1403841797 : Nat.Prime 1403841797 := 
  lucas 2 [2, 2, 7, 103, 486769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr103, pr486769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1336512776514417049 : Extra.Classified 1336512776514417049 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [1601, 594653, 1403841797] ⟨pr1601, pr594653, pr1403841797, trivial⟩ (by decide +kernel)⟩
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr75641 : Nat.Prime 75641 := 
  lucas 3 [2, 2, 2, 5, 31, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr31, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr1769531 : Nat.Prime 1769531 := 
  lucas 6 [2, 5, 7, 17, 1487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr17, pr1487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68263038129211 : Nat.Prime 68263038129211 := 
  lucas 10 [2, 3, 5, 17, 75641, 1769531] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr17, pr75641, pr1769531, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1336931601760597691 : Extra.Classified 1336931601760597691 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 3917, 68263038129211] ⟨pr5, pr3917, pr68263038129211, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr6917 : Nat.Prime 6917 := by norm_num
theorem pr6343 : Nat.Prime 6343 := by norm_num
theorem pr101489 : Nat.Prime 101489 := 
  lucas 3 [2, 2, 2, 2, 6343] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr6343, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr14699867708221 : Nat.Prime 14699867708221 := 
  lucas 2 [2, 2, 3, 5, 349, 6917, 101489] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr349, pr6917, pr101489, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2734175393729107 : Nat.Prime 2734175393729107 := 
  lucas 11 [2, 3, 31, 14699867708221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr14699867708221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1337011767533533387 : Extra.Classified 1337011767533533387 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 163, 2734175393729107] ⟨pr3, pr163, pr2734175393729107, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr14281 : Nat.Prime 14281 := 
  lucas 19 [2, 2, 2, 3, 5, 7, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr7, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709 : Nat.Prime 1709 := by norm_num
theorem pr30638953 : Nat.Prime 30638953 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 83, 1709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr83, pr1709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3727967643996361 : Nat.Prime 3727967643996361 := 
  lucas 7 [2, 2, 2, 3, 5, 71, 14281, 30638953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr71, pr14281, pr30638953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1338340384194693727 : Extra.Classified 1338340384194693727 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [359, 3727967643996361] ⟨pr359, pr3727967643996361, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr863 : Nat.Prime 863 := by norm_num
theorem pr652429 : Nat.Prime 652429 := 
  lucas 2 [2, 2, 3, 3, 3, 7, 863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr7, pr863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr413639987 : Nat.Prime 413639987 := 
  lucas 2 [2, 317, 652429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr317, pr652429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3011 : Nat.Prime 3011 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr3236361307 : Nat.Prime 3236361307 := 
  lucas 2 [2, 3, 359, 499, 3011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr359, pr499, pr3011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1338688448954785057 : Extra.Classified 1338688448954785057 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [413639987, 3236361307] ⟨pr413639987, pr3236361307, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr32059 : Nat.Prime 32059 := 
  lucas 2 [2, 3, 3, 13, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr128237 : Nat.Prime 128237 := 
  lucas 2 [2, 2, 32059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr32059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1741 : Nat.Prime 1741 := by norm_num
theorem pr2137 : Nat.Prime 2137 := by norm_num
theorem pr571 : Nat.Prime 571 := by norm_num
theorem pr497113158439 : Nat.Prime 497113158439 := 
  lucas 6 [2, 3, 3, 13, 571, 1741, 2137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr571, pr1741, pr2137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1338714302073583927 : Extra.Classified 1338714302073583927 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 128237, 497113158439] ⟨pr3, pr7, pr128237, pr497113158439, trivial⟩ (by decide +kernel)⟩
theorem pr19709 : Nat.Prime 19709 := 
  lucas 2 [2, 2, 13, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr38214329 : Nat.Prime 38214329 := 
  lucas 3 [2, 2, 2, 149, 32059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr149, pr32059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6267149957 : Nat.Prime 6267149957 := 
  lucas 2 [2, 2, 41, 38214329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr38214329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2343914083919 : Nat.Prime 2343914083919 := 
  lucas 7 [2, 11, 17, 6267149957] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr17, pr6267149957, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1339689877718828071 : Extra.Classified 1339689877718828071 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [29, 19709, 2343914083919] ⟨pr29, pr19709, pr2343914083919, trivial⟩ (by decide +kernel)⟩
theorem pr15619 : Nat.Prime 15619 := 
  lucas 7 [2, 3, 19, 137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3533 : Nat.Prime 3533 := by norm_num
theorem pr49463 : Nat.Prime 49463 := 
  lucas 5 [2, 7, 3533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr3533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr98927 : Nat.Prime 98927 := 
  lucas 5 [2, 49463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr49463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5539913 : Nat.Prime 5539913 := 
  lucas 3 [2, 2, 2, 7, 98927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr98927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17923 : Nat.Prime 17923 := 
  lucas 2 [2, 3, 29, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71693 : Nat.Prime 71693 := 
  lucas 2 [2, 2, 17923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28596454755049 : Nat.Prime 28596454755049 := 
  lucas 7 [2, 2, 2, 3, 3, 71693, 5539913] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr71693, pr5539913, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1339944080457331057 : Extra.Classified 1339944080457331057 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 15619, 28596454755049] ⟨pr3, pr15619, pr28596454755049, trivial⟩ (by decide +kernel)⟩
theorem pr5653 : Nat.Prime 5653 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr10177 : Nat.Prime 10177 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 3, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr64663 : Nat.Prime 64663 := 
  lucas 6 [2, 3, 13, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr120079 : Nat.Prime 120079 := 
  lucas 3 [2, 3, 3, 7, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1340117649003415207 : Extra.Classified 1340117649003415207 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 5653, 10177, 64663, 120079] ⟨pr3, pr5653, pr10177, pr64663, pr120079, trivial⟩ (by decide +kernel)⟩
theorem pr823 : Nat.Prime 823 := by norm_num
theorem pr172830001 : Nat.Prime 172830001 := 
  lucas 13 [2, 2, 2, 2, 3, 5, 5, 5, 5, 7, 823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr5, pr5, pr7, pr823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr632713 : Nat.Prime 632713 := 
  lucas 5 [2, 2, 2, 3, 41, 643] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr41, pr643, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7754530529 : Nat.Prime 7754530529 := 
  lucas 3 [2, 2, 2, 2, 2, 383, 632713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr383, pr632713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1340215519081602577 : Extra.Classified 1340215519081602577 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [172830001, 7754530529] ⟨pr172830001, pr7754530529, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1326079828853633389, 1326599897496243941, 1327246620383777879, 1327408190350621303, 1327491066110806921, 1327729393839166049, 1328548078287703109, 1328577842021093309, 1329864438899626337, 1329951327379331071, 1331463536471062633, 1331464912277416303, 1333999522446701791, 1334342066520805031, 1336512776514417049, 1336931601760597691, 1337011767533533387, 1338340384194693727, 1338688448954785057, 1338714302073583927, 1339689877718828071, 1339944080457331057, 1340117649003415207, 1340215519081602577]
theorem checked : Safe Extra.Classified entries :=
  cons item1326079828853633389 (
  cons item1326599897496243941 (
  cons item1327246620383777879 (
  cons item1327408190350621303 (
  cons item1327491066110806921 (
  cons item1327729393839166049 (
  cons item1328548078287703109 (
  cons item1328577842021093309 (
  cons item1329864438899626337 (
  cons item1329951327379331071 (
  cons item1331463536471062633 (
  cons item1331464912277416303 (
  cons item1333999522446701791 (
  cons item1334342066520805031 (
  cons item1336512776514417049 (
  cons item1336931601760597691 (
  cons item1337011767533533387 (
  cons item1338340384194693727 (
  cons item1338688448954785057 (
  cons item1338714302073583927 (
  cons item1339689877718828071 (
  cons item1339944080457331057 (
  cons item1340117649003415207 (
  cons item1340215519081602577 (nil))))))))))))))))))))))))
end Sieve.Check15b75
