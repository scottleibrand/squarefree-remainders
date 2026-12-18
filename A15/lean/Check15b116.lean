import Extra
namespace Sieve.Check15b116
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr27793 : Nat.Prime 27793 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr266711 : Nat.Prime 266711 := 
  lucas 11 [2, 5, 149, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr149, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11201863 : Nat.Prime 11201863 := 
  lucas 3 [2, 3, 7, 266711] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr266711, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr6385061911 : Nat.Prime 6385061911 := 
  lucas 3 [2, 3, 5, 19, 11201863] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr11201863, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr48978967091108749 : Nat.Prime 48978967091108749 := 
  lucas 2 [2, 2, 3, 23, 27793, 6385061911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr27793, pr6385061911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1910179716553245307 : Extra.Classified 1910179716553245307 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 13, 48978967091108749] ⟨pr3, pr13, pr48978967091108749, trivial⟩ (by decide +kernel)⟩
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr51673 : Nat.Prime 51673 := 
  lucas 7 [2, 2, 2, 3, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr2671 : Nat.Prime 2671 := by norm_num
theorem pr7079 : Nat.Prime 7079 := by norm_num
theorem pr14159 : Nat.Prime 14159 := 
  lucas 13 [2, 7079] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7079, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr169909 : Nat.Prime 169909 := 
  lucas 2 [2, 2, 3, 14159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr14159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699091 : Nat.Prime 1699091 := 
  lucas 2 [2, 5, 169909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr169909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6162973458839 : Nat.Prime 6162973458839 := 
  lucas 7 [2, 7, 97, 2671, 1699091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr97, pr2671, pr1699091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1910755965231525883 : Nat.Prime 1910755965231525883 := 
  lucas 2 [2, 3, 51673, 6162973458839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr51673, pr6162973458839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1910755965231525899 : Extra.Classified 1910755965231525899 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [1910755965231525883] ⟨pr1910755965231525883, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr3347 : Nat.Prime 3347 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr12541 : Nat.Prime 12541 := 
  lucas 14 [2, 2, 3, 5, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1493 : Nat.Prime 1493 := by norm_num
theorem pr447901 : Nat.Prime 447901 := 
  lucas 2 [2, 2, 3, 5, 5, 1493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr5, pr1493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18424174726481 : Nat.Prime 18424174726481 := 
  lucas 6 [2, 2, 2, 2, 5, 41, 12541, 447901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr41, pr12541, pr447901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1911637097095489373 : Extra.Classified 1911637097095489373 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [31, 3347, 18424174726481] ⟨pr31, pr3347, pr18424174726481, trivial⟩ (by decide +kernel)⟩
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr3677 : Nat.Prime 3677 := by norm_num
theorem pr4969 : Nat.Prime 4969 := by norm_num
theorem pr616157 : Nat.Prime 616157 := 
  lucas 2 [2, 2, 31, 4969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr4969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1261889537 : Nat.Prime 1261889537 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 616157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr616157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1911875543502428729 : Extra.Classified 1911875543502428729 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 23, 3583, 3677, 1261889537] ⟨pr5, pr23, pr3583, pr3677, pr1261889537, trivial⟩ (by decide +kernel)⟩
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr1423361 : Nat.Prime 1423361 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr1426207723 : Nat.Prime 1426207723 := 
  lucas 2 [2, 3, 167, 1423361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr167, pr1423361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17114492677 : Nat.Prime 17114492677 := 
  lucas 5 [2, 2, 3, 1426207723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1426207723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr12733182551689 : Nat.Prime 12733182551689 := 
  lucas 11 [2, 2, 2, 3, 31, 17114492677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr17114492677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1912358487890519939 : Extra.Classified 1912358487890519939 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [101, 1487, 12733182551689] ⟨pr101, pr1487, pr12733182551689, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr53281 : Nat.Prime 53281 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr532811 : Nat.Prime 532811 := 
  lucas 2 [2, 5, 53281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr53281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr498711097 : Nat.Prime 498711097 := 
  lucas 10 [2, 2, 2, 3, 3, 13, 532811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr532811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6483627271122497 : Nat.Prime 6483627271122497 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 11, 59, 313, 498711097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr11, pr59, pr313, pr498711097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1912670044981136617 : Extra.Classified 1912670044981136617 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 59, 6483627271122497] ⟨pr5, pr59, pr6483627271122497, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr4703 : Nat.Prime 4703 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr136649 : Nat.Prime 136649 := 
  lucas 3 [2, 2, 2, 19, 29, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr29, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1639789 : Nat.Prime 1639789 := 
  lucas 2 [2, 2, 3, 136649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr136649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr125651 : Nat.Prime 125651 := 
  lucas 6 [2, 5, 5, 7, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5277343 : Nat.Prime 5277343 := 
  lucas 3 [2, 3, 7, 125651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr125651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1912828912027592771 : Extra.Classified 1912828912027592771 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [47, 4703, 1639789, 5277343] ⟨pr47, pr4703, pr1639789, pr5277343, trivial⟩ (by decide +kernel)⟩
theorem pr10529 : Nat.Prime 10529 := 
  lucas 3 [2, 2, 2, 2, 2, 7, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr7, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr7671751 : Nat.Prime 7671751 := 
  lucas 3 [2, 3, 5, 5, 5, 53, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr53, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr8651326198187 : Nat.Prime 8651326198187 := 
  lucas 2 [2, 7, 7, 37, 311, 7671751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr37, pr311, pr7671751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1912886084354929391 : Extra.Classified 1912886084354929391 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 10529, 8651326198187] ⟨pr3, pr7, pr10529, pr8651326198187, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr153437 : Nat.Prime 153437 := 
  lucas 2 [2, 2, 89, 431] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89, pr431, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2887 : Nat.Prime 2887 := by norm_num
theorem pr617819 : Nat.Prime 617819 := 
  lucas 2 [2, 107, 2887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr2887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1137555526837 : Nat.Prime 1137555526837 := 
  lucas 2 [2, 2, 3, 153437, 617819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr153437, pr617819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr20576104369427657 : Nat.Prime 20576104369427657 := 
  lucas 3 [2, 2, 2, 7, 17, 19, 1137555526837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr17, pr19, pr1137555526837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1913577706356772117 : Extra.Classified 1913577706356772117 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 20576104369427657] ⟨pr3, pr31, pr20576104369427657, trivial⟩ (by decide +kernel)⟩
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr749402749 : Nat.Prime 749402749 := 
  lucas 11 [2, 2, 3, 3, 107, 257, 757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr107, pr257, pr757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr71237 : Nat.Prime 71237 := 
  lucas 2 [2, 2, 11, 1619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr427423 : Nat.Prime 427423 := 
  lucas 3 [2, 3, 71237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr71237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1709693 : Nat.Prime 1709693 := 
  lucas 2 [2, 2, 427423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr427423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1914185459414209159 : Nat.Prime 1914185459414209159 := 
  lucas 6 [2, 3, 3, 83, 1709693, 749402749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr83, pr1709693, pr749402749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1914185459414209223 : Extra.Classified 1914185459414209223 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [1914185459414209159] ⟨pr1914185459414209159, trivial⟩ (by decide +kernel)⟩
theorem pr1523 : Nat.Prime 1523 := by norm_num
theorem pr5011 : Nat.Prime 5011 := by norm_num
theorem pr1142509 : Nat.Prime 1142509 := 
  lucas 2 [2, 2, 3, 19, 5011] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr19, pr5011, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4570037 : Nat.Prime 4570037 := 
  lucas 2 [2, 2, 1142509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1142509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1567 : Nat.Prime 1567 := by norm_num
theorem pr2084111 : Nat.Prime 2084111 := 
  lucas 7 [2, 5, 7, 19, 1567] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr19, pr1567, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4168223 : Nat.Prime 4168223 := 
  lucas 5 [2, 2084111] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2084111, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1914760680892242019 : Nat.Prime 1914760680892242019 := 
  lucas 3 [2, 3, 11, 1523, 4168223, 4570037] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr1523, pr4168223, pr4570037, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1914760680892242023 : Extra.Classified 1914760680892242023 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [1914760680892242019] ⟨pr1914760680892242019, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr36551 : Nat.Prime 36551 := 
  lucas 7 [2, 5, 5, 17, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr17, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr464270803 : Nat.Prime 464270803 := 
  lucas 2 [2, 3, 29, 73, 36551] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr73, pr36551, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15391 : Nat.Prime 15391 := 
  lucas 12 [2, 3, 3, 3, 3, 5, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153911 : Nat.Prime 153911 := 
  lucas 7 [2, 5, 15391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13399 : Nat.Prime 13399 := 
  lucas 3 [2, 3, 7, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4124506979 : Nat.Prime 4124506979 := 
  lucas 2 [2, 13399, 153911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13399, pr153911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1914888167119434649 : Extra.Classified 1914888167119434649 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [464270803, 4124506979] ⟨pr464270803, pr4124506979, trivial⟩ (by decide +kernel)⟩
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr7499 : Nat.Prime 7499 := by norm_num
theorem pr1049861 : Nat.Prime 1049861 := 
  lucas 2 [2, 2, 5, 7, 7499] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7499, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr11987 : Nat.Prime 11987 := 
  lucas 2 [2, 13, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr287689 : Nat.Prime 287689 := 
  lucas 11 [2, 2, 2, 3, 11987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3584604941 : Nat.Prime 3584604941 := 
  lucas 3 [2, 2, 5, 7, 89, 287689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr89, pr287689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1915538496333271357 : Extra.Classified 1915538496333271357 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [509, 1049861, 3584604941] ⟨pr509, pr1049861, pr3584604941, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr56247979 : Nat.Prime 56247979 := 
  lucas 2 [2, 3, 61, 313, 491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr61, pr313, pr491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5279 : Nat.Prime 5279 := by norm_num
theorem pr358973 : Nat.Prime 358973 := 
  lucas 2 [2, 2, 17, 5279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr5279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2422980691868041 : Nat.Prime 2422980691868041 := 
  lucas 11 [2, 2, 2, 3, 5, 358973, 56247979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr358973, pr56247979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1916577727267620433 : Extra.Classified 1916577727267620433 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 113, 2422980691868041] ⟨pr7, pr113, pr2422980691868041, trivial⟩ (by decide +kernel)⟩
theorem pr5179 : Nat.Prime 5179 := by norm_num
theorem pr9547 : Nat.Prime 9547 := by norm_num
theorem pr5281 : Nat.Prime 5281 := by norm_num
theorem pr940019 : Nat.Prime 940019 := 
  lucas 2 [2, 89, 5281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr5281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1846197317 : Nat.Prime 1846197317 := 
  lucas 2 [2, 2, 491, 940019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr491, pr940019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1916947609974209873 : Extra.Classified 1916947609974209873 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 5179, 9547, 1846197317] ⟨pr3, pr7, pr5179, pr9547, pr1846197317, trivial⟩ (by decide +kernel)⟩
theorem pr2203 : Nat.Prime 2203 := by norm_num
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr17207 : Nat.Prime 17207 := 
  lucas 5 [2, 7, 1229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757109 : Nat.Prime 757109 := 
  lucas 2 [2, 2, 11, 17207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr17207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3113232209 : Nat.Prime 3113232209 := 
  lucas 3 [2, 2, 2, 2, 257, 757109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr257, pr757109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr41449573630627 : Nat.Prime 41449573630627 := 
  lucas 3 [2, 3, 7, 317, 3113232209] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr317, pr3113232209, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1917581624873696909 : Extra.Classified 1917581624873696909 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 2203, 41449573630627] ⟨pr3, pr7, pr2203, pr41449573630627, trivial⟩ (by decide +kernel)⟩
theorem pr9437 : Nat.Prime 9437 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr127657 : Nat.Prime 127657 := 
  lucas 5 [2, 2, 2, 3, 3, 3, 3, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr360503369 : Nat.Prime 360503369 := 
  lucas 3 [2, 2, 2, 353, 127657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr353, pr127657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67763097264193 : Nat.Prime 67763097264193 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 3, 11, 89, 360503369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr11, pr89, pr360503369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1918441046646568039 : Extra.Classified 1918441046646568039 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 9437, 67763097264193] ⟨pr3, pr9437, pr67763097264193, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr9829 : Nat.Prime 9829 := by norm_num
theorem pr39317 : Nat.Prime 39317 := 
  lucas 2 [2, 2, 9829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr9829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16707523249 : Nat.Prime 16707523249 := 
  lucas 11 [2, 2, 2, 2, 3, 3, 13, 227, 39317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr13, pr227, pr39317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8921817414967 : Nat.Prime 8921817414967 := 
  lucas 3 [2, 3, 89, 16707523249] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr89, pr16707523249, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1918467320557773073 : Extra.Classified 1918467320557773073 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 229, 313, 8921817414967] ⟨pr3, pr229, pr313, pr8921817414967, trivial⟩ (by decide +kernel)⟩
theorem pr198901 : Nat.Prime 198901 := 
  lucas 2 [2, 2, 3, 3, 5, 5, 13, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr5, pr13, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr595519 : Nat.Prime 595519 := 
  lucas 3 [2, 3, 7, 11, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1931 : Nat.Prime 1931 := by norm_num
theorem pr11587 : Nat.Prime 11587 := 
  lucas 2 [2, 3, 1931] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1931, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5399543 : Nat.Prime 5399543 := 
  lucas 5 [2, 233, 11587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr11587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1918716664803749399 : Extra.Classified 1918716664803749399 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 198901, 595519, 5399543] ⟨pr3, pr198901, pr595519, pr5399543, trivial⟩ (by decide +kernel)⟩
theorem pr6269 : Nat.Prime 6269 := by norm_num
theorem pr12539 : Nat.Prime 12539 := 
  lucas 2 [2, 6269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr100313 : Nat.Prime 100313 := 
  lucas 3 [2, 2, 2, 12539] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr12539, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4910621 : Nat.Prime 4910621 := 
  lucas 2 [2, 2, 5, 11, 13, 17, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr13, pr17, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39284969 : Nat.Prime 39284969 := 
  lucas 3 [2, 2, 2, 4910621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4910621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4782080706433 : Nat.Prime 4782080706433 := 
  lucas 5 [2, 2, 2, 2, 2, 2, 2, 3, 317, 39284969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr317, pr39284969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr959409723808827059 : Nat.Prime 959409723808827059 := 
  lucas 2 [2, 100313, 4782080706433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr100313, pr4782080706433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1918819447617654119 : Nat.Prime 1918819447617654119 := 
  lucas 13 [2, 959409723808827059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr959409723808827059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1918819447617654121 : Extra.Classified 1918819447617654121 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [1918819447617654119] ⟨pr1918819447617654119, trivial⟩ (by decide +kernel)⟩
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr14411 : Nat.Prime 14411 := 
  lucas 2 [2, 5, 11, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr13056367 : Nat.Prime 13056367 := 
  lucas 3 [2, 3, 151, 14411] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr151, pr14411, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr11503 : Nat.Prime 11503 := 
  lucas 3 [2, 3, 3, 3, 3, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69019 : Nat.Prime 69019 := 
  lucas 2 [2, 3, 11503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2131306721 : Nat.Prime 2131306721 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 193, 69019] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr193, pr69019, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1920071468987039887 : Extra.Classified 1920071468987039887 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [3, 23, 13056367, 2131306721] ⟨pr3, pr23, pr13056367, pr2131306721, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr3964843 : Nat.Prime 3964843 := 
  lucas 2 [2, 3, 3, 3, 7, 17, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr17, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1921336254702642341 : Extra.Classified 1921336254702642341 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [59, 101, 113, 383, 1879, 3964843] ⟨pr59, pr101, pr113, pr383, pr1879, pr3964843, trivial⟩ (by decide +kernel)⟩
theorem pr2741 : Nat.Prime 2741 := by norm_num
theorem pr317957 : Nat.Prime 317957 := 
  lucas 2 [2, 2, 29, 2741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr29, pr2741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr829 : Nat.Prime 829 := by norm_num
theorem pr505691 : Nat.Prime 505691 := 
  lucas 6 [2, 5, 61, 829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr61, pr829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6793 : Nat.Prime 6793 := by norm_num
theorem pr1086881 : Nat.Prime 1086881 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 6793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr6793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1922331564249446333 : Extra.Classified 1922331564249446333 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 317957, 505691, 1086881] ⟨pr11, pr317957, pr505691, pr1086881, trivial⟩ (by decide +kernel)⟩
theorem pr1259 : Nat.Prime 1259 := by norm_num
theorem pr67987 : Nat.Prime 67987 := 
  lucas 2 [2, 3, 3, 3, 1259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr1259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1847 : Nat.Prime 1847 := by norm_num
theorem pr251143979 : Nat.Prime 251143979 := 
  lucas 2 [2, 1847, 67987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1847, pr67987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2969 : Nat.Prime 2969 := by norm_num
theorem pr290963 : Nat.Prime 290963 := 
  lucas 2 [2, 7, 7, 2969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr2969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25022819 : Nat.Prime 25022819 := 
  lucas 2 [2, 43, 290963] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr43, pr290963, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37705981976740807 : Nat.Prime 37705981976740807 := 
  lucas 3 [2, 3, 25022819, 251143979] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr25022819, pr251143979, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1923005080813781189 : Extra.Classified 1923005080813781189 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 17, 37705981976740807] ⟨pr3, pr17, pr37705981976740807, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1910179716553245307, 1910755965231525899, 1911637097095489373, 1911875543502428729, 1912358487890519939, 1912670044981136617, 1912828912027592771, 1912886084354929391, 1913577706356772117, 1914185459414209223, 1914760680892242023, 1914888167119434649, 1915538496333271357, 1916577727267620433, 1916947609974209873, 1917581624873696909, 1918441046646568039, 1918467320557773073, 1918716664803749399, 1918819447617654121, 1920071468987039887, 1921336254702642341, 1922331564249446333, 1923005080813781189]
theorem checked : Safe Extra.Classified entries :=
  cons item1910179716553245307 (
  cons item1910755965231525899 (
  cons item1911637097095489373 (
  cons item1911875543502428729 (
  cons item1912358487890519939 (
  cons item1912670044981136617 (
  cons item1912828912027592771 (
  cons item1912886084354929391 (
  cons item1913577706356772117 (
  cons item1914185459414209223 (
  cons item1914760680892242023 (
  cons item1914888167119434649 (
  cons item1915538496333271357 (
  cons item1916577727267620433 (
  cons item1916947609974209873 (
  cons item1917581624873696909 (
  cons item1918441046646568039 (
  cons item1918467320557773073 (
  cons item1918716664803749399 (
  cons item1918819447617654121 (
  cons item1920071468987039887 (
  cons item1921336254702642341 (
  cons item1922331564249446333 (
  cons item1923005080813781189 (nil))))))))))))))))))))))))
end Sieve.Check15b116
