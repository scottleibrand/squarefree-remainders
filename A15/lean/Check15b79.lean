import Extra
namespace Sieve.Check15b79
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr5146751 : Nat.Prime 5146751 := 
  lucas 14 [2, 5, 5, 5, 7, 17, 173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr7, pr17, pr173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr2749 : Nat.Prime 2749 := by norm_num
theorem pr7966603 : Nat.Prime 7966603 := 
  lucas 2 [2, 3, 3, 7, 23, 2749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr23, pr2749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31866413 : Nat.Prime 31866413 := 
  lucas 2 [2, 2, 7966603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7966603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1384067672208961573 : Extra.Classified 1384067672208961573 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 29, 97, 5146751, 31866413] ⟨pr3, pr29, pr97, pr5146751, pr31866413, trivial⟩ (by decide +kernel)⟩
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr14323 : Nat.Prime 14323 := 
  lucas 5 [2, 3, 7, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr78382571 : Nat.Prime 78382571 := 
  lucas 7 [2, 5, 7, 31, 41, 881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr31, pr41, pr881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292210224689 : Nat.Prime 292210224689 := 
  lucas 3 [2, 2, 2, 2, 233, 78382571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr233, pr78382571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1385343252961001089 : Extra.Classified 1385343252961001089 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [331, 14323, 292210224689] ⟨pr331, pr14323, pr292210224689, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr41954618059 : Nat.Prime 41954618059 := 
  lucas 2 [2, 3, 83, 101, 521, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83, pr101, pr521, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1385612305367750849 : Extra.Classified 1385612305367750849 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 11, 109, 787, 41954618059] ⟨pr5, pr7, pr11, pr109, pr787, pr41954618059, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr336727 : Nat.Prime 336727 := 
  lucas 3 [2, 3, 3, 13, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1207503023 : Nat.Prime 1207503023 := 
  lucas 11 [2, 11, 163, 336727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr163, pr336727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr282555707383 : Nat.Prime 282555707383 := 
  lucas 3 [2, 3, 3, 13, 1207503023] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr1207503023, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4520891318129 : Nat.Prime 4520891318129 := 
  lucas 3 [2, 2, 2, 2, 282555707383] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr282555707383, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10578885684421861 : Nat.Prime 10578885684421861 := 
  lucas 26 [2, 2, 3, 3, 5, 13, 4520891318129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr13, pr4520891318129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1385834024659264303 : Extra.Classified 1385834024659264303 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [131, 10578885684421861] ⟨pr131, pr10578885684421861, trivial⟩ (by decide +kernel)⟩
theorem pr569034721 : Nat.Prime 569034721 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 23, 23, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr5, pr23, pr23, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr401 : Nat.Prime 401 := by norm_num
theorem pr16843 : Nat.Prime 16843 := 
  lucas 2 [2, 3, 7, 401] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr401, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr774779 : Nat.Prime 774779 := 
  lucas 2 [2, 23, 16843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr16843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2435905177 : Nat.Prime 2435905177 := 
  lucas 5 [2, 2, 2, 3, 131, 774779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr131, pr774779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1386114622776650621 : Extra.Classified 1386114622776650621 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [569034721, 2435905177] ⟨pr569034721, pr2435905177, trivial⟩ (by decide +kernel)⟩
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr12329 : Nat.Prime 12329 := 
  lucas 3 [2, 2, 2, 23, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr23, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2391827 : Nat.Prime 2391827 := 
  lucas 2 [2, 97, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr97, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111492623779 : Nat.Prime 111492623779 := 
  lucas 2 [2, 3, 17, 457, 2391827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr457, pr2391827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr345627133714901 : Nat.Prime 345627133714901 := 
  lucas 2 [2, 2, 5, 5, 31, 111492623779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr31, pr111492623779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1386310433330472007 : Extra.Classified 1386310433330472007 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 191, 345627133714901] ⟨pr3, pr7, pr191, pr345627133714901, trivial⟩ (by decide +kernel)⟩
theorem pr3169 : Nat.Prime 3169 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr5711 : Nat.Prime 5711 := by norm_num
theorem pr2837 : Nat.Prime 2837 := by norm_num
theorem pr136177 : Nat.Prime 136177 := 
  lucas 5 [2, 2, 2, 2, 3, 2837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr2837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr20834766431131 : Nat.Prime 20834766431131 := 
  lucas 2 [2, 3, 5, 19, 47, 5711, 136177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr47, pr5711, pr136177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1386532871225336983 : Extra.Classified 1386532871225336983 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 3169, 20834766431131] ⟨pr3, pr7, pr3169, pr20834766431131, trivial⟩ (by decide +kernel)⟩
theorem pr124424269 : Nat.Prime 124424269 := 
  lucas 2 [2, 2, 3, 29, 29, 12329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr29, pr29, pr12329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr90749 : Nat.Prime 90749 := 
  lucas 2 [2, 2, 7, 7, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6170933 : Nat.Prime 6170933 := 
  lucas 2 [2, 2, 17, 90749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr90749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr530700239 : Nat.Prime 530700239 := 
  lucas 11 [2, 43, 6170933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr6170933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1386671775209706127 : Extra.Classified 1386671775209706127 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 124424269, 530700239] ⟨pr3, pr7, pr124424269, pr530700239, trivial⟩ (by decide +kernel)⟩
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr5881 : Nat.Prime 5881 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr22549 : Nat.Prime 22549 := 
  lucas 2 [2, 2, 3, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43294081 : Nat.Prime 43294081 := 
  lucas 14 [2, 2, 2, 2, 2, 2, 2, 3, 5, 22549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr22549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr851507985109 : Nat.Prime 851507985109 := 
  lucas 2 [2, 2, 3, 11, 149, 43294081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr149, pr43294081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1387138013538010049 : Extra.Classified 1387138013538010049 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [277, 5881, 851507985109] ⟨pr277, pr5881, pr851507985109, trivial⟩ (by decide +kernel)⟩
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr6911 : Nat.Prime 6911 := by norm_num
theorem pr41467 : Nat.Prime 41467 := 
  lucas 14 [2, 3, 6911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr6911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr4259 : Nat.Prime 4259 := by norm_num
theorem pr59627 : Nat.Prime 59627 := 
  lucas 2 [2, 7, 4259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr4259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr42618875267 : Nat.Prime 42618875267 := 
  lucas 2 [2, 11, 53, 613, 59627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr53, pr613, pr59627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1387312367046901121 : Extra.Classified 1387312367046901121 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [5, 157, 41467, 42618875267] ⟨pr5, pr157, pr41467, pr42618875267, trivial⟩ (by decide +kernel)⟩
theorem pr2099 : Nat.Prime 2099 := by norm_num
theorem pr25189 : Nat.Prime 25189 := 
  lucas 2 [2, 2, 3, 2099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1426801 : Nat.Prime 1426801 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 5, 29, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr5, pr29, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263527291099 : Nat.Prime 263527291099 := 
  lucas 2 [2, 3, 3, 31, 331, 1426801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr31, pr331, pr1426801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1387339687517976607 : Extra.Classified 1387339687517976607 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 19, 25189, 263527291099] ⟨pr11, pr19, pr25189, pr263527291099, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr1109 : Nat.Prime 1109 := by norm_num
theorem pr8389 : Nat.Prime 8389 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr792861169 : Nat.Prime 792861169 := 
  lucas 17 [2, 2, 2, 2, 3, 11, 179, 8389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr179, pr8389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23785835071 : Nat.Prime 23785835071 := 
  lucas 11 [2, 3, 5, 792861169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr792861169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr52756982187479 : Nat.Prime 52756982187479 := 
  lucas 11 [2, 1109, 23785835071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1109, pr23785835071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1388088958334759977 : Extra.Classified 1388088958334759977 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [83, 317, 52756982187479] ⟨pr83, pr317, pr52756982187479, trivial⟩ (by decide +kernel)⟩
theorem pr1823 : Nat.Prime 1823 := by norm_num
theorem pr11302601 : Nat.Prime 11302601 := 
  lucas 3 [2, 2, 2, 5, 5, 31, 1823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr31, pr1823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22605203 : Nat.Prime 22605203 := 
  lucas 2 [2, 11302601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11302601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr125933 : Nat.Prime 125933 := 
  lucas 2 [2, 2, 19, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr292416427 : Nat.Prime 292416427 := 
  lucas 2 [2, 3, 3, 3, 43, 125933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr43, pr125933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20469149891 : Nat.Prime 20469149891 := 
  lucas 2 [2, 5, 7, 292416427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr292416427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1388127865570448683 : Extra.Classified 1388127865570448683 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 22605203, 20469149891] ⟨pr3, pr22605203, pr20469149891, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr17183 : Nat.Prime 17183 := 
  lucas 5 [2, 11, 11, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr11, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1777 : Nat.Prime 1777 := by norm_num
theorem pr476237 : Nat.Prime 476237 := 
  lucas 2 [2, 2, 67, 1777] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr1777, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr80841135502601 : Nat.Prime 80841135502601 := 
  lucas 3 [2, 2, 2, 5, 5, 11, 19, 31, 131, 476237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr11, pr19, pr31, pr131, pr476237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1389093231341193239 : Extra.Classified 1389093231341193239 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [17183, 80841135502601] ⟨pr17183, pr80841135502601, trivial⟩ (by decide +kernel)⟩
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr6983 : Nat.Prime 6983 := by norm_num
theorem pr4203767 : Nat.Prime 4203767 := 
  lucas 5 [2, 7, 43, 6983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr43, pr6983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr13337 : Nat.Prime 13337 := 
  lucas 3 [2, 2, 2, 1667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16927 : Nat.Prime 16927 := 
  lucas 6 [2, 3, 7, 13, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1806043193 : Nat.Prime 1806043193 := 
  lucas 3 [2, 2, 2, 13337, 16927] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13337, pr16927, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1389369813881369681 : Extra.Classified 1389369813881369681 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 61, 4203767, 1806043193] ⟨pr3, pr61, pr4203767, pr1806043193, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr1271521 : Nat.Prime 1271521 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 3, 5, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr7757 : Nat.Prime 7757 := by norm_num
theorem pr39514159 : Nat.Prime 39514159 := 
  lucas 3 [2, 3, 3, 283, 7757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr283, pr7757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1390075376415871709 : Extra.Classified 1390075376415871709 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [73, 379, 1271521, 39514159] ⟨pr73, pr379, pr1271521, pr39514159, trivial⟩ (by decide +kernel)⟩
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr18973 : Nat.Prime 18973 := 
  lucas 2 [2, 2, 3, 3, 17, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr17, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30768589993 : Nat.Prime 30768589993 := 
  lucas 5 [2, 2, 2, 3, 7, 7, 7, 197, 18973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr7, pr7, pr197, pr18973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5323 : Nat.Prime 5323 := by norm_num
theorem pr1637812045327391 : Nat.Prime 1637812045327391 := 
  lucas 13 [2, 5, 5323, 30768589993] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5323, pr30768589993, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1390502426482955983 : Extra.Classified 1390502426482955983 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 283, 1637812045327391] ⟨pr3, pr283, pr1637812045327391, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr32574209 : Nat.Prime 32574209 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 19, 37, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr37, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4637 : Nat.Prime 4637 := by norm_num
theorem pr27823 : Nat.Prime 27823 := 
  lucas 6 [2, 3, 4637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14231464501 : Nat.Prime 14231464501 := 
  lucas 13 [2, 2, 3, 5, 5, 5, 11, 31, 27823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr5, pr11, pr31, pr27823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1390736097094964159 : Extra.Classified 1390736097094964159 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 32574209, 14231464501] ⟨pr3, pr32574209, pr14231464501, trivial⟩ (by decide +kernel)⟩
theorem pr3257 : Nat.Prime 3257 := by norm_num
theorem pr19543 : Nat.Prime 19543 := 
  lucas 3 [2, 3, 3257] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3257, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78173 : Nat.Prime 78173 := 
  lucas 2 [2, 2, 19543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1563461 : Nat.Prime 1563461 := 
  lucas 2 [2, 2, 5, 78173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr78173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr85213 : Nat.Prime 85213 := 
  lucas 6 [2, 2, 3, 3, 3, 3, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr511279 : Nat.Prime 511279 := 
  lucas 13 [2, 3, 85213] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr85213, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr463677933596063903 : Nat.Prime 463677933596063903 := 
  lucas 5 [2, 29, 73, 137, 511279, 1563461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr73, pr137, pr511279, pr1563461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391033800788192733 : Extra.Classified 1391033800788192733 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 463677933596063903] ⟨pr3, pr463677933596063903, trivial⟩ (by decide +kernel)⟩
theorem pr42487 : Nat.Prime 42487 := 
  lucas 5 [2, 3, 73, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr52513933 : Nat.Prime 52513933 := 
  lucas 2 [2, 2, 3, 103, 42487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr103, pr42487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr525139331 : Nat.Prime 525139331 := 
  lucas 2 [2, 5, 52513933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr52513933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr278214447354287419 : Nat.Prime 278214447354287419 := 
  lucas 3 [2, 3, 3, 3, 3, 13, 13, 37, 523, 525139331] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr13, pr13, pr37, pr523, pr525139331, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391072236771437607 : Extra.Classified 1391072236771437607 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [5, 278214447354287419] ⟨pr5, pr278214447354287419, trivial⟩ (by decide +kernel)⟩
theorem pr1697 : Nat.Prime 1697 := by norm_num
theorem pr2851 : Nat.Prime 2851 := by norm_num
theorem pr34213 : Nat.Prime 34213 := 
  lucas 2 [2, 2, 3, 2851] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2851, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr155569 : Nat.Prime 155569 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr16366441146415909 : Nat.Prime 16366441146415909 := 
  lucas 2 [2, 2, 3, 151, 1697, 34213, 155569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr151, pr1697, pr34213, pr155569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391147497445352329 : Extra.Classified 1391147497445352329 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 17, 16366441146415909] ⟨pr5, pr17, pr16366441146415909, trivial⟩ (by decide +kernel)⟩
theorem pr1297 : Nat.Prime 1297 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1639409 : Nat.Prime 1639409 := 
  lucas 3 [2, 2, 2, 2, 79, 1297] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr79, pr1297, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2141 : Nat.Prime 2141 := by norm_num
theorem pr25693 : Nat.Prime 25693 := 
  lucas 2 [2, 2, 3, 2141] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr2141, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40413136333 : Nat.Prime 40413136333 := 
  lucas 2 [2, 2, 3, 23, 41, 139, 25693] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr41, pr139, pr25693, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391326847873491153 : Extra.Classified 1391326847873491153 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 1639409, 40413136333] ⟨pr3, pr7, pr1639409, pr40413136333, trivial⟩ (by decide +kernel)⟩
theorem pr419 : Nat.Prime 419 := by norm_num
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr12539 : Nat.Prime 12539 := 
  lucas 2 [2, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr132469 : Nat.Prime 132469 := 
  lucas 6 [2, 2, 3, 7, 19, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr19, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391399965399589833 : Extra.Classified 1391399965399589833 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 31, 37, 83, 419, 12539, 132469] ⟨pr3, pr7, pr31, pr37, pr83, pr419, pr12539, pr132469, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr8779 : Nat.Prime 8779 := by norm_num
theorem pr35117 : Nat.Prime 35117 := 
  lucas 2 [2, 2, 8779] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr8779, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6833 : Nat.Prime 6833 := by norm_num
theorem pr113212434335489 : Nat.Prime 113212434335489 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 19, 97, 6833, 35117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr19, pr97, pr6833, pr35117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1391494030417495307 : Extra.Classified 1391494030417495307 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 17, 241, 113212434335489] ⟨pr3, pr17, pr241, pr113212434335489, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1384067672208961573, 1385343252961001089, 1385612305367750849, 1385834024659264303, 1386114622776650621, 1386310433330472007, 1386532871225336983, 1386671775209706127, 1387138013538010049, 1387312367046901121, 1387339687517976607, 1388088958334759977, 1388127865570448683, 1389093231341193239, 1389369813881369681, 1390075376415871709, 1390502426482955983, 1390736097094964159, 1391033800788192733, 1391072236771437607, 1391147497445352329, 1391326847873491153, 1391399965399589833, 1391494030417495307]
theorem checked : Safe Extra.Classified entries :=
  cons item1384067672208961573 (
  cons item1385343252961001089 (
  cons item1385612305367750849 (
  cons item1385834024659264303 (
  cons item1386114622776650621 (
  cons item1386310433330472007 (
  cons item1386532871225336983 (
  cons item1386671775209706127 (
  cons item1387138013538010049 (
  cons item1387312367046901121 (
  cons item1387339687517976607 (
  cons item1388088958334759977 (
  cons item1388127865570448683 (
  cons item1389093231341193239 (
  cons item1389369813881369681 (
  cons item1390075376415871709 (
  cons item1390502426482955983 (
  cons item1390736097094964159 (
  cons item1391033800788192733 (
  cons item1391072236771437607 (
  cons item1391147497445352329 (
  cons item1391326847873491153 (
  cons item1391399965399589833 (
  cons item1391494030417495307 (nil))))))))))))))))))))))))
end Sieve.Check15b79
