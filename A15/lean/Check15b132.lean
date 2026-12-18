import Extra
namespace Sieve.Check15b132
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr3463 : Nat.Prime 3463 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr17491 : Nat.Prime 17491 := 
  lucas 3 [2, 3, 5, 11, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11831 : Nat.Prime 11831 := 
  lucas 7 [2, 5, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23663 : Nat.Prime 23663 := 
  lucas 5 [2, 11831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9933348793 : Nat.Prime 9933348793 := 
  lucas 43 [2, 2, 2, 3, 17491, 23663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17491, pr23663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2801204359627 : Nat.Prime 2801204359627 := 
  lucas 3 [2, 3, 47, 9933348793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr9933348793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2163227265517607507 : Extra.Classified 2163227265517607507 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [223, 3463, 2801204359627] ⟨pr223, pr3463, pr2801204359627, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr17737 : Nat.Prime 17737 := 
  lucas 7 [2, 2, 2, 3, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70949 : Nat.Prime 70949 := 
  lucas 2 [2, 2, 17737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr17625211 : Nat.Prime 17625211 := 
  lucas 2 [2, 3, 5, 149, 3943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr149, pr3943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2164296216522567971 : Extra.Classified 2164296216522567971 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 73, 1129, 70949, 17625211] ⟨pr3, pr7, pr73, pr1129, pr70949, pr17625211, trivial⟩ (by decide +kernel)⟩
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr14771 : Nat.Prime 14771 := 
  lucas 2 [2, 5, 7, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3001 : Nat.Prime 3001 := by norm_num
theorem pr36013 : Nat.Prime 36013 := 
  lucas 2 [2, 2, 3, 3001] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3001, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1063896047 : Nat.Prime 1063896047 := 
  lucas 5 [2, 14771, 36013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr14771, pr36013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3701 : Nat.Prime 3701 := by norm_num
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr72150370142508829 : Nat.Prime 72150370142508829 := 
  lucas 2 [2, 2, 3, 3, 509, 3701, 1063896047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr509, pr3701, pr1063896047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr721503701425088291 : Nat.Prime 721503701425088291 := 
  lucas 2 [2, 5, 72150370142508829] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr72150370142508829, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2164511104275264889 : Extra.Classified 2164511104275264889 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 721503701425088291] ⟨pr3, pr721503701425088291, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr331937 : Nat.Prime 331937 := 
  lucas 3 [2, 2, 2, 2, 2, 11, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr11, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr2311 : Nat.Prime 2311 := by norm_num
theorem pr1284917 : Nat.Prime 1284917 := 
  lucas 2 [2, 2, 139, 2311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr139, pr2311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23128507 : Nat.Prime 23128507 := 
  lucas 2 [2, 3, 3, 1284917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1284917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2165456102368005749 : Extra.Classified 2165456102368005749 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 167, 563, 331937, 23128507] ⟨pr3, pr167, pr563, pr331937, pr23128507, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr20369 : Nat.Prime 20369 := 
  lucas 3 [2, 2, 2, 2, 19, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr19, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40739 : Nat.Prime 40739 := 
  lucas 2 [2, 20369] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr20369, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr491 : Nat.Prime 491 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11887 : Nat.Prime 11887 := 
  lucas 3 [2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1399 : Nat.Prime 1399 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr7593717173191 : Nat.Prime 7593717173191 := 
  lucas 6 [2, 3, 5, 31, 491, 1399, 11887] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr31, pr491, pr1399, pr11887, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2165523107430397171 : Extra.Classified 2165523107430397171 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 40739, 7593717173191] ⟨pr7, pr40739, pr7593717173191, trivial⟩ (by decide +kernel)⟩
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr6653 : Nat.Prime 6653 := by norm_num
theorem pr678607 : Nat.Prime 678607 := 
  lucas 3 [2, 3, 17, 6653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr6653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr71681149 : Nat.Prime 71681149 := 
  lucas 10 [2, 2, 3, 3, 7, 11, 19, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr11, pr19, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr1063891613459 : Nat.Prime 1063891613459 := 
  lucas 2 [2, 41, 181, 71681149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr181, pr71681149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2165892888403716887 : Extra.Classified 2165892888403716887 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 678607, 1063891613459] ⟨pr3, pr678607, pr1063891613459, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr6113 : Nat.Prime 6113 := by norm_num
theorem pr12227 : Nat.Prime 12227 := 
  lucas 2 [2, 6113] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr6113, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr317903 : Nat.Prime 317903 := 
  lucas 5 [2, 13, 12227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr12227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr1217568491 : Nat.Prime 1217568491 := 
  lucas 2 [2, 5, 383, 317903] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr383, pr317903, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2167519090124220929 : Nat.Prime 2167519090124220929 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 53, 227, 1217568491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr17, pr17, pr53, pr227, pr1217568491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2167519090124222977 : Extra.Classified 2167519090124222977 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [2167519090124220929] ⟨pr2167519090124220929, trivial⟩ (by decide +kernel)⟩
theorem pr8513 : Nat.Prime 8513 := by norm_num
theorem pr588641 : Nat.Prime 588641 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 13, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr13, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6607 : Nat.Prime 6607 := by norm_num
theorem pr4915609 : Nat.Prime 4915609 := 
  lucas 7 [2, 2, 2, 3, 31, 6607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr6607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23148231978953 : Nat.Prime 23148231978953 := 
  lucas 3 [2, 2, 2, 588641, 4915609] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr588641, pr4915609, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2167669887205095787 : Extra.Classified 2167669887205095787 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [11, 8513, 23148231978953] ⟨pr11, pr8513, pr23148231978953, trivial⟩ (by decide +kernel)⟩
theorem pr6277 : Nat.Prime 6277 := by norm_num
theorem pr7867 : Nat.Prime 7867 := by norm_num
theorem pr31469 : Nat.Prime 31469 := 
  lucas 2 [2, 2, 7867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3719 : Nat.Prime 3719 := by norm_num
theorem pr29753 : Nat.Prime 29753 := 
  lucas 3 [2, 2, 2, 3719] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3719, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1019 : Nat.Prime 1019 := by norm_num
theorem pr345379422679847 : Nat.Prime 345379422679847 := 
  lucas 5 [2, 181, 1019, 29753, 31469] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr181, pr1019, pr29753, pr31469, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2167946636161399627 : Extra.Classified 2167946636161399627 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [6277, 345379422679847] ⟨pr6277, pr345379422679847, trivial⟩ (by decide +kernel)⟩
theorem pr2789 : Nat.Prime 2789 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr94873 : Nat.Prime 94873 := 
  lucas 5 [2, 2, 2, 3, 59, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr59, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr527683627 : Nat.Prime 527683627 := 
  lucas 2 [2, 3, 3, 3, 103, 94873] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr103, pr94873, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11777898554641 : Nat.Prime 11777898554641 := 
  lucas 13 [2, 2, 2, 2, 3, 3, 5, 31, 527683627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr5, pr31, pr527683627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr70667391327847 : Nat.Prime 70667391327847 := 
  lucas 5 [2, 3, 11777898554641] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11777898554641, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2168004898547018129 : Extra.Classified 2168004898547018129 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 2789, 70667391327847] ⟨pr11, pr2789, pr70667391327847, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr13697 : Nat.Prime 13697 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr8723812003 : Nat.Prime 8723812003 := 
  lucas 2 [2, 3, 23, 23, 23, 73, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr23, pr23, pr73, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7537373570593 : Nat.Prime 7537373570593 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 3, 3, 8723812003] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr8723812003, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2168027521724658757 : Extra.Classified 2168027521724658757 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 13697, 7537373570593] ⟨pr3, pr7, pr13697, pr7537373570593, trivial⟩ (by decide +kernel)⟩
theorem pr3137 : Nat.Prime 3137 := by norm_num
theorem pr81563 : Nat.Prime 81563 := 
  lucas 2 [2, 13, 3137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr3137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr18619723 : Nat.Prime 18619723 := 
  lucas 2 [2, 3, 3, 11, 11, 83, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr11, pr83, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr292329651101 : Nat.Prime 292329651101 := 
  lucas 2 [2, 2, 5, 5, 157, 18619723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr157, pr18619723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2169738783280328537 : Extra.Classified 2169738783280328537 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 13, 81563, 292329651101] ⟨pr7, pr13, pr81563, pr292329651101, trivial⟩ (by decide +kernel)⟩
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr20921 : Nat.Prime 20921 := 
  lucas 3 [2, 2, 2, 5, 523] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr523, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3179993 : Nat.Prime 3179993 := 
  lucas 3 [2, 2, 2, 19, 20921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr20921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr4099 : Nat.Prime 4099 := by norm_num
theorem pr2297 : Nat.Prime 2297 := by norm_num
theorem pr682371917023 : Nat.Prime 682371917023 := 
  lucas 3 [2, 3, 47, 257, 2297, 4099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr47, pr257, pr2297, pr4099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2169937919529720841 : Extra.Classified 2169937919529720841 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [3179993, 682371917023] ⟨pr3179993, pr682371917023, trivial⟩ (by decide +kernel)⟩
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr1487 : Nat.Prime 1487 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr117541 : Nat.Prime 117541 := 
  lucas 10 [2, 2, 3, 3, 5, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8933117 : Nat.Prime 8933117 := 
  lucas 2 [2, 2, 19, 117541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr117541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr6158383662397 : Nat.Prime 6158383662397 := 
  lucas 2 [2, 2, 3, 7, 29, 283, 8933117] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr29, pr283, pr8933117, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2170331411918290391 : Extra.Classified 2170331411918290391 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 79, 1487, 6158383662397] ⟨pr3, pr79, pr1487, pr6158383662397, trivial⟩ (by decide +kernel)⟩
theorem pr5953 : Nat.Prime 5953 := by norm_num
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr6366569203986421 : Nat.Prime 6366569203986421 := 
  lucas 18 [2, 2, 3, 5, 11, 13, 13, 13, 29, 29, 877, 5953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr11, pr13, pr13, pr13, pr29, pr29, pr877, pr5953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2171000098559370073 : Extra.Classified 2171000098559370073 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [11, 31, 6366569203986421] ⟨pr11, pr31, pr6366569203986421, trivial⟩ (by decide +kernel)⟩
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1609 : Nat.Prime 1609 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr1871 : Nat.Prime 1871 := by norm_num
theorem pr48647 : Nat.Prime 48647 := 
  lucas 5 [2, 13, 1871] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr1871, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1751293 : Nat.Prime 1751293 := 
  lucas 2 [2, 2, 3, 3, 48647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr48647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10507759 : Nat.Prime 10507759 := 
  lucas 3 [2, 3, 1751293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1751293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51046693223 : Nat.Prime 51046693223 := 
  lucas 5 [2, 7, 347, 10507759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr347, pr10507759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2171215710578174429 : Extra.Classified 2171215710578174429 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 17, 311, 1609, 51046693223] ⟨pr5, pr17, pr311, pr1609, pr51046693223, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr414521 : Nat.Prime 414521 := 
  lucas 3 [2, 2, 2, 5, 43, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr43, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr457333 : Nat.Prime 457333 := 
  lucas 6 [2, 2, 3, 23, 1657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr1657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr308153719399 : Nat.Prime 308153719399 := 
  lucas 3 [2, 3, 7, 61, 263, 457333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr61, pr263, pr457333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2171515194622878959 : Extra.Classified 2171515194622878959 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 414521, 308153719399] ⟨pr17, pr414521, pr308153719399, trivial⟩ (by decide +kernel)⟩
theorem pr8537 : Nat.Prime 8537 := by norm_num
theorem pr7159 : Nat.Prime 7159 := by norm_num
theorem pr733396597 : Nat.Prime 733396597 := 
  lucas 5 [2, 2, 3, 7159, 8537] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7159, pr8537, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13306747855969 : Nat.Prime 13306747855969 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 3, 3, 7, 733396597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr733396597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr2171581409607004987 : Nat.Prime 2171581409607004987 := 
  lucas 2 [2, 3, 59, 461, 13306747855969] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr59, pr461, pr13306747855969, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2171581409607004991 : Extra.Classified 2171581409607004991 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [2171581409607004987] ⟨pr2171581409607004987, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr1157159 : Nat.Prime 1157159 := 
  lucas 11 [2, 29, 71, 281] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr71, pr281, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2207 : Nat.Prime 2207 := by norm_num
theorem pr17657 : Nat.Prime 17657 := 
  lucas 3 [2, 2, 2, 2207] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2207, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr724866440041758523 : Nat.Prime 724866440041758523 := 
  lucas 3 [2, 3, 1667, 3547, 17657, 1157159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1667, pr3547, pr17657, pr1157159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2174599320125275633 : Extra.Classified 2174599320125275633 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 724866440041758523] ⟨pr3, pr724866440041758523, trivial⟩ (by decide +kernel)⟩
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr6029 : Nat.Prime 6029 := by norm_num
theorem pr1877 : Nat.Prime 1877 := by norm_num
theorem pr15017 : Nat.Prime 15017 := 
  lucas 3 [2, 2, 2, 1877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr1877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2767 : Nat.Prime 2767 := by norm_num
theorem pr16603 : Nat.Prime 16603 := 
  lucas 2 [2, 3, 2767] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2767, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2174729378982684437 : Extra.Classified 2174729378982684437 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 31, 59, 113, 6029, 15017, 16603] ⟨pr7, pr31, pr59, pr113, pr6029, pr15017, pr16603, trivial⟩ (by decide +kernel)⟩
theorem pr61543 : Nat.Prime 61543 := 
  lucas 3 [2, 3, 3, 13, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr785288681 : Nat.Prime 785288681 := 
  lucas 3 [2, 2, 2, 5, 11, 29, 61543] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr29, pr61543, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr923153131 : Nat.Prime 923153131 := 
  lucas 2 [2, 3, 3, 5, 41, 101, 2477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr41, pr101, pr2477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2174825113812030649 : Extra.Classified 2174825113812030649 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 785288681, 923153131] ⟨pr3, pr785288681, pr923153131, trivial⟩ (by decide +kernel)⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr1051 : Nat.Prime 1051 := by norm_num
theorem pr3613 : Nat.Prime 3613 := by norm_num
theorem pr44808427 : Nat.Prime 44808427 := 
  lucas 2 [2, 3, 3, 13, 53, 3613] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr53, pr3613, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1117880636797 : Nat.Prime 1117880636797 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 7, 11, 44808427] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr7, pr11, pr44808427, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4699570197094589 : Nat.Prime 4699570197094589 := 
  lucas 2 [2, 2, 1051, 1117880636797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1051, pr1117880636797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2175901001254794739 : Extra.Classified 2175901001254794739 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [463, 4699570197094589] ⟨pr463, pr4699570197094589, trivial⟩ (by decide +kernel)⟩
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr5849 : Nat.Prime 5849 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr4603 : Nat.Prime 4603 := by norm_num
theorem pr31741 : Nat.Prime 31741 := 
  lucas 6 [2, 2, 3, 5, 23, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr23, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr518960779297 : Nat.Prime 518960779297 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 37, 4603, 31741] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr37, pr4603, pr31741, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2176382945843545709 : Extra.Classified 2176382945843545709 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 239, 5849, 518960779297] ⟨pr3, pr239, pr5849, pr518960779297, trivial⟩ (by decide +kernel)⟩
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr43969 : Nat.Prime 43969 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4007 : Nat.Prime 4007 := by norm_num
theorem pr216379 : Nat.Prime 216379 := 
  lucas 2 [2, 3, 3, 3, 4007] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr4007, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr38669 : Nat.Prime 38669 := 
  lucas 2 [2, 2, 7, 1381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr568966849469 : Nat.Prime 568966849469 := 
  lucas 2 [2, 2, 17, 38669, 216379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr38669, pr216379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item2176470596174318203 : Extra.Classified 2176470596174318203 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 29, 43969, 568966849469] ⟨pr3, pr29, pr43969, pr568966849469, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [2163227265517607507, 2164296216522567971, 2164511104275264889, 2165456102368005749, 2165523107430397171, 2165892888403716887, 2167519090124222977, 2167669887205095787, 2167946636161399627, 2168004898547018129, 2168027521724658757, 2169738783280328537, 2169937919529720841, 2170331411918290391, 2171000098559370073, 2171215710578174429, 2171515194622878959, 2171581409607004991, 2174599320125275633, 2174729378982684437, 2174825113812030649, 2175901001254794739, 2176382945843545709, 2176470596174318203]
theorem checked : Safe Extra.Classified entries :=
  cons item2163227265517607507 (
  cons item2164296216522567971 (
  cons item2164511104275264889 (
  cons item2165456102368005749 (
  cons item2165523107430397171 (
  cons item2165892888403716887 (
  cons item2167519090124222977 (
  cons item2167669887205095787 (
  cons item2167946636161399627 (
  cons item2168004898547018129 (
  cons item2168027521724658757 (
  cons item2169738783280328537 (
  cons item2169937919529720841 (
  cons item2170331411918290391 (
  cons item2171000098559370073 (
  cons item2171215710578174429 (
  cons item2171515194622878959 (
  cons item2171581409607004991 (
  cons item2174599320125275633 (
  cons item2174729378982684437 (
  cons item2174825113812030649 (
  cons item2175901001254794739 (
  cons item2176382945843545709 (
  cons item2176470596174318203 (nil))))))))))))))))))))))))
end Sieve.Check15b132
