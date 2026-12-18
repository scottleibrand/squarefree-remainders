import Extra
namespace Sieve.Check15b77
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr953 : Nat.Prime 953 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr30497 : Nat.Prime 30497 := 
  lucas 3 [2, 2, 2, 2, 2, 953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr19384333 : Nat.Prime 19384333 := 
  lucas 5 [2, 2, 3, 11, 19, 59, 131] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr19, pr59, pr131, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr116305999 : Nat.Prime 116305999 := 
  lucas 3 [2, 3, 19384333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19384333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr49657776721043 : Nat.Prime 49657776721043 := 
  lucas 5 [2, 7, 30497, 116305999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr30497, pr116305999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1355806277814637541 : Extra.Classified 1355806277814637541 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 19, 479, 49657776721043] ⟨pr3, pr19, pr479, pr49657776721043, trivial⟩ (by decide +kernel)⟩
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr2371 : Nat.Prime 2371 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr5434333 : Nat.Prime 5434333 := 
  lucas 2 [2, 2, 3, 191, 2371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr191, pr2371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr10119871 : Nat.Prime 10119871 := 
  lucas 3 [2, 3, 3, 3, 5, 37, 1013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr37, pr1013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1356225503388451679 : Extra.Classified 1356225503388451679 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 13, 271, 5434333, 10119871] ⟨pr7, pr13, pr271, pr5434333, pr10119871, trivial⟩ (by decide +kernel)⟩
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr353 : Nat.Prime 353 := by norm_num
theorem pr1171 : Nat.Prime 1171 := by norm_num
theorem pr32789 : Nat.Prime 32789 := 
  lucas 2 [2, 2, 7, 1171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr1171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65579 : Nat.Prime 65579 := 
  lucas 2 [2, 32789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr32789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2677 : Nat.Prime 2677 := by norm_num
theorem pr48187 : Nat.Prime 48187 := 
  lucas 2 [2, 3, 3, 2677] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2677, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr192749 : Nat.Prime 192749 := 
  lucas 2 [2, 2, 48187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr48187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1356280424411752471 : Extra.Classified 1356280424411752471 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 173, 251, 353, 65579, 192749] ⟨pr7, pr173, pr251, pr353, pr65579, pr192749, trivial⟩ (by decide +kernel)⟩
theorem pr1433 : Nat.Prime 1433 := by norm_num
theorem pr5090017 : Nat.Prime 5090017 := 
  lucas 10 [2, 2, 2, 2, 2, 3, 37, 1433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr37, pr1433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13437644881 : Nat.Prime 13437644881 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 11, 5090017] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr11, pr5090017, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr179119 : Nat.Prime 179119 := 
  lucas 3 [2, 3, 3, 3, 31, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr16837187 : Nat.Prime 16837187 := 
  lucas 2 [2, 47, 179119] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr47, pr179119, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1357512838205938483 : Nat.Prime 1357512838205938483 := 
  lucas 2 [2, 3, 16837187, 13437644881] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr16837187, pr13437644881, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1357512838205939507 : Extra.Classified 1357512838205939507 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [1357512838205938483] ⟨pr1357512838205938483, trivial⟩ (by decide +kernel)⟩
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1194241 : Nat.Prime 1194241 := 
  lucas 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5540173 : Nat.Prime 5540173 := 
  lucas 14 [2, 2, 3, 11, 19, 47, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr19, pr47, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1357976083987757299 : Extra.Classified 1357976083987757299 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 109, 269, 1194241, 5540173] ⟨pr7, pr109, pr269, pr1194241, pr5540173, trivial⟩ (by decide +kernel)⟩
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr881 : Nat.Prime 881 := by norm_num
theorem pr3643 : Nat.Prime 3643 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr1932084239 : Nat.Prime 1932084239 := 
  lucas 7 [2, 7, 17, 31, 307, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr31, pr307, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1358017142800817767 : Extra.Classified 1358017142800817767 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 73, 881, 3643, 1932084239] ⟨pr3, pr73, pr881, pr3643, pr1932084239, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1097 : Nat.Prime 1097 := by norm_num
theorem pr8527 : Nat.Prime 8527 := by norm_num
theorem pr153487 : Nat.Prime 153487 := 
  lucas 3 [2, 3, 3, 8527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr8527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4789 : Nat.Prime 4789 := by norm_num
theorem pr421433 : Nat.Prime 421433 := 
  lucas 3 [2, 2, 2, 11, 4789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr4789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2528599 : Nat.Prime 2528599 := 
  lucas 13 [2, 3, 421433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr421433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55629179 : Nat.Prime 55629179 := 
  lucas 2 [2, 11, 2528599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2528599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1358153564877327341 : Extra.Classified 1358153564877327341 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [5, 29, 1097, 153487, 55629179] ⟨pr5, pr29, pr1097, pr153487, pr55629179, trivial⟩ (by decide +kernel)⟩
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr25423 : Nat.Prime 25423 := 
  lucas 3 [2, 3, 19, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1301 : Nat.Prime 1301 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr23784883 : Nat.Prime 23784883 := 
  lucas 2 [2, 3, 11, 277, 1301] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr277, pr1301, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95139533 : Nat.Prime 95139533 := 
  lucas 2 [2, 2, 23784883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23784883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13319534621 : Nat.Prime 13319534621 := 
  lucas 2 [2, 2, 5, 7, 95139533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr95139533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1358214962494099025 : Extra.Classified 1358214962494099025 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 191, 25423, 13319534621] ⟨pr3, pr7, pr191, pr25423, pr13319534621, trivial⟩ (by decide +kernel)⟩
theorem pr10531 : Nat.Prime 10531 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr22861 : Nat.Prime 22861 := 
  lucas 2 [2, 2, 3, 3, 5, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274333 : Nat.Prime 274333 := 
  lucas 2 [2, 2, 3, 22861] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr22861, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr39503953 : Nat.Prime 39503953 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 274333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr274333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr1434467541337 : Nat.Prime 1434467541337 := 
  lucas 5 [2, 2, 2, 3, 17, 89, 39503953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr89, pr39503953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43034026240111 : Nat.Prime 43034026240111 := 
  lucas 6 [2, 3, 5, 1434467541337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1434467541337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1359573991003826831 : Extra.Classified 1359573991003826831 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 10531, 43034026240111] ⟨pr3, pr10531, pr43034026240111, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr83617 : Nat.Prime 83617 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 13, 67] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr67, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr88651 : Nat.Prime 88651 := 
  lucas 3 [2, 3, 3, 5, 5, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36702073 : Nat.Prime 36702073 := 
  lucas 13 [2, 2, 2, 3, 3, 3, 3, 11, 19, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr3, pr11, pr19, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1360312910347865503 : Extra.Classified 1360312910347865503 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 83617, 88651, 36702073] ⟨pr5, pr83617, pr88651, pr36702073, trivial⟩ (by decide +kernel)⟩
theorem pr877 : Nat.Prime 877 := by norm_num
theorem pr15787 : Nat.Prime 15787 := 
  lucas 2 [2, 3, 3, 877] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr877, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63149 : Nat.Prime 63149 := 
  lucas 2 [2, 2, 15787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4801 : Nat.Prime 4801 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr59557 : Nat.Prime 59557 := 
  lucas 2 [2, 2, 3, 7, 709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr249424717 : Nat.Prime 249424717 := 
  lucas 2 [2, 2, 3, 349, 59557] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr349, pr59557, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7184928397903 : Nat.Prime 7184928397903 := 
  lucas 3 [2, 3, 4801, 249424717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4801, pr249424717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1361163130197533737 : Extra.Classified 1361163130197533737 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 63149, 7184928397903] ⟨pr3, pr63149, pr7184928397903, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr16369 : Nat.Prime 16369 := 
  lucas 7 [2, 2, 2, 2, 3, 11, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr613 : Nat.Prime 613 := by norm_num
theorem pr3917 : Nat.Prime 3917 := by norm_num
theorem pr117511 : Nat.Prime 117511 := 
  lucas 6 [2, 3, 5, 3917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr3917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31406929949 : Nat.Prime 31406929949 := 
  lucas 2 [2, 2, 109, 613, 117511] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr109, pr613, pr117511, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1570346497451 : Nat.Prime 1570346497451 := 
  lucas 6 [2, 5, 5, 31406929949] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr31406929949, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1362365096289097223 : Extra.Classified 1362365096289097223 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [53, 16369, 1570346497451] ⟨pr53, pr16369, pr1570346497451, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr421 : Nat.Prime 421 := by norm_num
theorem pr3803 : Nat.Prime 3803 := by norm_num
theorem pr64756594099 : Nat.Prime 64756594099 := 
  lucas 2 [2, 3, 3, 3, 7, 107, 421, 3803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr107, pr421, pr3803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr143371099335187 : Nat.Prime 143371099335187 := 
  lucas 3 [2, 3, 3, 3, 41, 64756594099] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr41, pr64756594099, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr56774955336734053 : Nat.Prime 56774955336734053 := 
  lucas 2 [2, 2, 3, 3, 11, 143371099335187] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr143371099335187, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1362598928081617273 : Nat.Prime 1362598928081617273 := 
  lucas 5 [2, 2, 2, 3, 56774955336734053] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr56774955336734053, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1362598928081617529 : Extra.Classified 1362598928081617529 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [1362598928081617273] ⟨pr1362598928081617273, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr27427 : Nat.Prime 27427 := 
  lucas 5 [2, 3, 7, 653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1699 : Nat.Prime 1699 := by norm_num
theorem pr6991 : Nat.Prime 6991 := by norm_num
theorem pr1277 : Nat.Prime 1277 := by norm_num
theorem pr99607 : Nat.Prime 99607 := 
  lucas 3 [2, 3, 13, 1277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7098617762179 : Nat.Prime 7098617762179 := 
  lucas 2 [2, 3, 1699, 6991, 99607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1699, pr6991, pr99607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1362856525542984287 : Extra.Classified 1362856525542984287 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 27427, 7098617762179] ⟨pr7, pr27427, pr7098617762179, trivial⟩ (by decide +kernel)⟩
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr1123 : Nat.Prime 1123 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr291491 : Nat.Prime 291491 := 
  lucas 2 [2, 5, 103, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr103, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr13084448009 : Nat.Prime 13084448009 := 
  lucas 6 [2, 2, 2, 31, 181, 291491] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr31, pr181, pr291491, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1363631980094472433 : Extra.Classified 1363631980094472433 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [17, 53, 103, 1123, 13084448009] ⟨pr17, pr53, pr103, pr1123, pr13084448009, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr23251 : Nat.Prime 23251 := 
  lucas 2 [2, 3, 5, 5, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1813579 : Nat.Prime 1813579 := 
  lucas 3 [2, 3, 13, 23251] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr23251, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3457 : Nat.Prime 3457 := by norm_num
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr130709171 : Nat.Prime 130709171 := 
  lucas 6 [2, 5, 19, 199, 3457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr199, pr3457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr261418343 : Nat.Prime 261418343 := 
  lucas 5 [2, 130709171] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr130709171, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1363993804738000633 : Extra.Classified 1363993804738000633 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 137, 1813579, 261418343] ⟨pr3, pr7, pr137, pr1813579, pr261418343, trivial⟩ (by decide +kernel)⟩
theorem pr383 : Nat.Prime 383 := by norm_num
theorem pr9743 : Nat.Prime 9743 := by norm_num
theorem pr34211 : Nat.Prime 34211 := 
  lucas 2 [2, 5, 11, 311] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr311, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr305621 : Nat.Prime 305621 := 
  lucas 2 [2, 2, 5, 7, 37, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr37, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1365552753322785133 : Extra.Classified 1365552753322785133 :=
  Or.inr ⟨⟨15, by decide, by decide, by decide, success [5, 7, 383, 9743, 34211, 305621] ⟨pr5, pr7, pr383, pr9743, pr34211, pr305621, trivial⟩ (by decide +kernel)⟩, by decide +kernel⟩
theorem pr2273 : Nat.Prime 2273 := by norm_num
theorem pr2127529 : Nat.Prime 2127529 := 
  lucas 7 [2, 2, 2, 3, 3, 13, 2273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr2273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7841 : Nat.Prime 7841 := by norm_num
theorem pr15683 : Nat.Prime 15683 := 
  lucas 2 [2, 7841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3199333 : Nat.Prime 3199333 := 
  lucas 2 [2, 2, 3, 17, 15683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr15683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1366936640117903227 : Extra.Classified 1366936640117903227 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 73, 131, 2127529, 3199333] ⟨pr3, pr7, pr73, pr131, pr2127529, pr3199333, trivial⟩ (by decide +kernel)⟩
theorem pr4357 : Nat.Prime 4357 := by norm_num
theorem pr683 : Nat.Prime 683 := by norm_num
theorem pr405703 : Nat.Prime 405703 := 
  lucas 7 [2, 3, 3, 3, 11, 683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr21379 : Nat.Prime 21379 := 
  lucas 2 [2, 3, 7, 509] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr509, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr85517 : Nat.Prime 85517 := 
  lucas 2 [2, 2, 21379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr21379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44825298458693 : Nat.Prime 44825298458693 := 
  lucas 2 [2, 2, 17, 19, 85517, 405703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr19, pr85517, pr405703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1367126777691677839 : Extra.Classified 1367126777691677839 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 4357, 44825298458693] ⟨pr7, pr4357, pr44825298458693, trivial⟩ (by decide +kernel)⟩
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr108263 : Nat.Prime 108263 := 
  lucas 5 [2, 7, 11, 19, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr19, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr769 : Nat.Prime 769 := by norm_num
theorem pr63059 : Nat.Prime 63059 := 
  lucas 2 [2, 41, 769] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr41, pr769, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr756709 : Nat.Prime 756709 := 
  lucas 2 [2, 2, 3, 63059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr63059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2360932081 : Nat.Prime 2360932081 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 13, 756709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr13, pr756709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1367212904296485779 : Extra.Classified 1367212904296485779 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 1783, 108263, 2360932081] ⟨pr3, pr1783, pr108263, pr2360932081, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr23857 : Nat.Prime 23857 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr50857 : Nat.Prime 50857 := 
  lucas 19 [2, 2, 2, 3, 13, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr13, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr203429 : Nat.Prime 203429 := 
  lucas 2 [2, 2, 50857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr50857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr406859 : Nat.Prime 406859 := 
  lucas 2 [2, 203429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr203429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr707953 : Nat.Prime 707953 := 
  lucas 10 [2, 2, 2, 2, 3, 7, 7, 7, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr7, pr7, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1367468278697316973 : Extra.Classified 1367468278697316973 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [199, 23857, 406859, 707953] ⟨pr199, pr23857, pr406859, pr707953, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr91823 : Nat.Prime 91823 := 
  lucas 5 [2, 31, 1481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr1481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2938337 : Nat.Prime 2938337 := 
  lucas 3 [2, 2, 2, 2, 2, 91823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr91823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr12816421 : Nat.Prime 12816421 := 
  lucas 11 [2, 2, 3, 5, 227, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr227, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2050627361 : Nat.Prime 2050627361 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 12816421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr12816421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1367773574304777187 : Extra.Classified 1367773574304777187 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [227, 2938337, 2050627361] ⟨pr227, pr2938337, pr2050627361, trivial⟩ (by decide +kernel)⟩
theorem pr2648449 : Nat.Prime 2648449 := 
  lucas 13 [2, 2, 2, 2, 2, 2, 2, 3, 3, 11, 11, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr11, pr11, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1621 : Nat.Prime 1621 := by norm_num
theorem pr228431321 : Nat.Prime 228431321 := 
  lucas 3 [2, 2, 2, 5, 13, 271, 1621] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13, pr271, pr1621, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1367879459000422673 : Extra.Classified 1367879459000422673 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 17, 19, 2648449, 228431321] ⟨pr7, pr17, pr19, pr2648449, pr228431321, trivial⟩ (by decide +kernel)⟩
theorem pr1151 : Nat.Prime 1151 := by norm_num
theorem pr1174021 : Nat.Prime 1174021 := 
  lucas 10 [2, 2, 3, 5, 17, 1151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr17, pr1151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr303013 : Nat.Prime 303013 := 
  lucas 2 [2, 2, 3, 3, 19, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr19, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9090391 : Nat.Prime 9090391 := 
  lucas 6 [2, 3, 5, 303013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr303013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr65186469065944789 : Nat.Prime 65186469065944789 := 
  lucas 2 [2, 2, 3, 509, 1174021, 9090391] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr509, pr1174021, pr9090391, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1368915850384840633 : Extra.Classified 1368915850384840633 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 7, 65186469065944789] ⟨pr3, pr7, pr65186469065944789, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1355806277814637541, 1356225503388451679, 1356280424411752471, 1357512838205939507, 1357976083987757299, 1358017142800817767, 1358153564877327341, 1358214962494099025, 1359573991003826831, 1360312910347865503, 1361163130197533737, 1362365096289097223, 1362598928081617529, 1362856525542984287, 1363631980094472433, 1363993804738000633, 1365552753322785133, 1366936640117903227, 1367126777691677839, 1367212904296485779, 1367468278697316973, 1367773574304777187, 1367879459000422673, 1368915850384840633]
theorem checked : Safe Extra.Classified entries :=
  cons item1355806277814637541 (
  cons item1356225503388451679 (
  cons item1356280424411752471 (
  cons item1357512838205939507 (
  cons item1357976083987757299 (
  cons item1358017142800817767 (
  cons item1358153564877327341 (
  cons item1358214962494099025 (
  cons item1359573991003826831 (
  cons item1360312910347865503 (
  cons item1361163130197533737 (
  cons item1362365096289097223 (
  cons item1362598928081617529 (
  cons item1362856525542984287 (
  cons item1363631980094472433 (
  cons item1363993804738000633 (
  cons item1365552753322785133 (
  cons item1366936640117903227 (
  cons item1367126777691677839 (
  cons item1367212904296485779 (
  cons item1367468278697316973 (
  cons item1367773574304777187 (
  cons item1367879459000422673 (
  cons item1368915850384840633 (nil))))))))))))))))))))))))
end Sieve.Check15b77
