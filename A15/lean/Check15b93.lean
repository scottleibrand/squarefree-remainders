import Extra
namespace Sieve.Check15b93
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr257 : Nat.Prime 257 := by norm_num
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr2857 : Nat.Prime 2857 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr57471413 : Nat.Prime 57471413 := 
  lucas 2 [2, 2, 47, 107, 2857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr47, pr107, pr2857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr261494929151 : Nat.Prime 261494929151 := 
  lucas 7 [2, 5, 5, 7, 13, 57471413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr7, pr13, pr57471413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1576140027358250083 : Extra.Classified 1576140027358250083 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [47, 257, 499, 261494929151] ⟨pr47, pr257, pr499, pr261494929151, trivial⟩ (by decide +kernel)⟩
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr86711 : Nat.Prime 86711 := 
  lucas 7 [2, 5, 13, 23, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr23, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr1099337 : Nat.Prime 1099337 := 
  lucas 3 [2, 2, 2, 7, 67, 293] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr67, pr293, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2153 : Nat.Prime 2153 := by norm_num
theorem pr68897 : Nat.Prime 68897 := 
  lucas 3 [2, 2, 2, 2, 2, 2153] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2153, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5511761 : Nat.Prime 5511761 := 
  lucas 3 [2, 2, 2, 2, 5, 68897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr68897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1576219413251548829 : Extra.Classified 1576219413251548829 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 86711, 1099337, 5511761] ⟨pr3, pr86711, pr1099337, pr5511761, trivial⟩ (by decide +kernel)⟩
theorem pr1049 : Nat.Prime 1049 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr9159869 : Nat.Prime 9159869 := 
  lucas 2 [2, 2, 37, 59, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr37, pr59, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr724751 : Nat.Prime 724751 := 
  lucas 11 [2, 5, 5, 5, 13, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr5, pr13, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1583 : Nat.Prime 1583 := by norm_num
theorem pr11472808331 : Nat.Prime 11472808331 := 
  lucas 2 [2, 5, 1583, 724751] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1583, pr724751, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1576341320611031633 : Extra.Classified 1576341320611031633 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 9159869, 11472808331] ⟨pr3, pr5, pr9159869, pr11472808331, trivial⟩ (by decide +kernel)⟩
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr691 : Nat.Prime 691 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr427039 : Nat.Prime 427039 := 
  lucas 3 [2, 3, 103, 691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr103, pr691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1031629 : Nat.Prime 1031629 := 
  lucas 2 [2, 2, 3, 13, 17, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr17, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1577075165479820983 : Extra.Classified 1577075165479820983 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [7, 179, 2857, 427039, 1031629] ⟨pr7, pr179, pr2857, pr427039, pr1031629, trivial⟩ (by decide +kernel)⟩
theorem pr457 : Nat.Prime 457 := by norm_num
theorem pr82261 : Nat.Prime 82261 := 
  lucas 6 [2, 2, 3, 3, 5, 457] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr457, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2303309 : Nat.Prime 2303309 := 
  lucas 2 [2, 2, 7, 82261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr82261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr9109 : Nat.Prime 9109 := by norm_num
theorem pr9923563217 : Nat.Prime 9923563217 := 
  lucas 3 [2, 2, 2, 2, 7, 71, 137, 9109] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr7, pr71, pr137, pr9109, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1577135240415168673 : Extra.Classified 1577135240415168673 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 23, 2303309, 9923563217] ⟨pr3, pr23, pr2303309, pr9923563217, trivial⟩ (by decide +kernel)⟩
theorem pr9007 : Nat.Prime 9007 := by norm_num
theorem pr239 : Nat.Prime 239 := by norm_num
theorem pr3041 : Nat.Prime 3041 := by norm_num
theorem pr456151 : Nat.Prime 456151 := 
  lucas 3 [2, 3, 5, 5, 3041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr3041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11783327299477 : Nat.Prime 11783327299477 := 
  lucas 5 [2, 2, 3, 239, 9007, 456151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr239, pr9007, pr456151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1838199058718413 : Nat.Prime 1838199058718413 := 
  lucas 2 [2, 2, 3, 13, 11783327299477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr13, pr11783327299477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr525724930793466119 : Nat.Prime 525724930793466119 := 
  lucas 7 [2, 11, 13, 1838199058718413] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr13, pr1838199058718413, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1577174792380398373 : Extra.Classified 1577174792380398373 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 525724930793466119] ⟨pr3, pr525724930793466119, trivial⟩ (by decide +kernel)⟩
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr3371 : Nat.Prime 3371 := by norm_num
theorem pr1516951 : Nat.Prime 1516951 := 
  lucas 3 [2, 3, 3, 5, 5, 3371] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr3371, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47041 : Nat.Prime 47041 := 
  lucas 29 [2, 2, 2, 2, 2, 2, 3, 5, 7, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr509077703 : Nat.Prime 509077703 := 
  lucas 10 [2, 7, 773, 47041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr773, pr47041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1579242928166066909 : Extra.Classified 1579242928166066909 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 409, 1516951, 509077703] ⟨pr5, pr409, pr1516951, pr509077703, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr12433 : Nat.Prime 12433 := 
  lucas 13 [2, 2, 2, 2, 3, 7, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4519 : Nat.Prime 4519 := by norm_num
theorem pr224738909 : Nat.Prime 224738909 := 
  lucas 2 [2, 2, 4519, 12433] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr4519, pr12433, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7517 : Nat.Prime 7517 := by norm_num
theorem pr6757449515813 : Nat.Prime 6757449515813 := 
  lucas 2 [2, 2, 7517, 224738909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7517, pr224738909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1579276768891140929 : Extra.Classified 1579276768891140929 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 31, 359, 6757449515813] ⟨pr3, pr7, pr31, pr359, pr6757449515813, trivial⟩ (by decide +kernel)⟩
theorem pr1801 : Nat.Prime 1801 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr91463 : Nat.Prime 91463 := 
  lucas 5 [2, 7, 47, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr47, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr60548507 : Nat.Prime 60548507 := 
  lucas 2 [2, 331, 91463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr331, pr91463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr225686107634213843 : Nat.Prime 225686107634213843 := 
  lucas 5 [2, 7, 11, 89, 151, 1801, 60548507] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr11, pr89, pr151, pr1801, pr60548507, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1579802753439496903 : Extra.Classified 1579802753439496903 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [7, 225686107634213843] ⟨pr7, pr225686107634213843, trivial⟩ (by decide +kernel)⟩
theorem pr4177 : Nat.Prime 4177 := by norm_num
theorem pr1729279 : Nat.Prime 1729279 := 
  lucas 17 [2, 3, 3, 23, 4177] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr23, pr4177, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr12598633 : Nat.Prime 12598633 := 
  lucas 10 [2, 2, 2, 3, 3, 3, 17, 47, 73] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr17, pr47, pr73, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75591799 : Nat.Prime 75591799 := 
  lucas 3 [2, 3, 12598633] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr12598633, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9826933871 : Nat.Prime 9826933871 := 
  lucas 17 [2, 5, 13, 75591799] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr13, pr75591799, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1580396465108337853 : Extra.Classified 1580396465108337853 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 31, 1729279, 9826933871] ⟨pr3, pr31, pr1729279, pr9826933871, trivial⟩ (by decide +kernel)⟩
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr4253 : Nat.Prime 4253 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr842519 : Nat.Prime 842519 := 
  lucas 13 [2, 31, 107, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr107, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16570663693 : Nat.Prime 16570663693 := 
  lucas 6 [2, 2, 3, 11, 149, 842519] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr149, pr842519, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1582798759102263523 : Extra.Classified 1582798759102263523 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [37, 607, 4253, 16570663693] ⟨pr37, pr607, pr4253, pr16570663693, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr15013 : Nat.Prime 15013 := 
  lucas 2 [2, 2, 3, 3, 3, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150131 : Nat.Prime 150131 := 
  lucas 2 [2, 5, 15013] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr15013, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr91513 : Nat.Prime 91513 := 
  lucas 10 [2, 2, 2, 3, 3, 31, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr31, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr146054749 : Nat.Prime 146054749 := 
  lucas 6 [2, 2, 3, 7, 19, 91513] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr19, pr91513, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1359495422371379 : Nat.Prime 1359495422371379 := 
  lucas 2 [2, 31, 150131, 146054749] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr31, pr150131, pr146054749, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1583812167062658583 : Extra.Classified 1583812167062658583 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [5, 233, 1359495422371379] ⟨pr5, pr233, pr1359495422371379, trivial⟩ (by decide +kernel)⟩
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr4415069 : Nat.Prime 4415069 := 
  lucas 10 [2, 2, 7, 19, 43, 193] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr19, pr43, pr193, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr63841 : Nat.Prime 63841 := 
  lucas 17 [2, 2, 2, 2, 2, 3, 5, 7, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr158197999 : Nat.Prime 158197999 := 
  lucas 6 [2, 3, 7, 59, 63841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr59, pr63841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr51256151677 : Nat.Prime 51256151677 := 
  lucas 5 [2, 2, 3, 3, 3, 3, 158197999] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr158197999, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1584096124298944999 : Extra.Classified 1584096124298944999 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 4415069, 51256151677] ⟨pr7, pr4415069, pr51256151677, trivial⟩ (by decide +kernel)⟩
theorem pr719 : Nat.Prime 719 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11887 : Nat.Prime 11887 := 
  lucas 3 [2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr15373 : Nat.Prime 15373 := 
  lucas 2 [2, 2, 3, 3, 7, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr61493 : Nat.Prime 61493 := 
  lucas 2 [2, 2, 15373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr15373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr520309827406711 : Nat.Prime 520309827406711 := 
  lucas 6 [2, 3, 3, 5, 11, 719, 11887, 61493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr11, pr719, pr11887, pr61493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1584343424453435507 : Extra.Classified 1584343424453435507 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 5, 7, 29, 520309827406711] ⟨pr3, pr5, pr7, pr29, pr520309827406711, trivial⟩ (by decide +kernel)⟩
theorem pr2423 : Nat.Prime 2423 := by norm_num
theorem pr1753 : Nat.Prime 1753 := by norm_num
theorem pr3744409 : Nat.Prime 3744409 := 
  lucas 19 [2, 2, 2, 3, 89, 1753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr89, pr1753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89865817 : Nat.Prime 89865817 := 
  lucas 5 [2, 2, 2, 3, 3744409] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3744409, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1584466959619715767 : Extra.Classified 1584466959619715767 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [3, 73, 149, 223, 2423, 89865817] ⟨pr3, pr73, pr149, pr223, pr2423, pr89865817, trivial⟩ (by decide +kernel)⟩
theorem pr20899 : Nat.Prime 20899 := 
  lucas 2 [2, 3, 3, 3, 3, 3, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr3, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr376183 : Nat.Prime 376183 := 
  lucas 5 [2, 3, 3, 20899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr20899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr1031 : Nat.Prime 1031 := by norm_num
theorem pr531997 : Nat.Prime 531997 := 
  lucas 2 [2, 2, 3, 43, 1031] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr1031, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1262960879 : Nat.Prime 1262960879 := 
  lucas 11 [2, 1187, 531997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr1187, pr531997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1585423423994789857 : Extra.Classified 1585423423994789857 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [47, 71, 376183, 1262960879] ⟨pr47, pr71, pr376183, pr1262960879, trivial⟩ (by decide +kernel)⟩
theorem pr3467 : Nat.Prime 3467 := by norm_num
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr80207 : Nat.Prime 80207 := 
  lucas 5 [2, 7, 17, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr17, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr1075027 : Nat.Prime 1075027 := 
  lucas 2 [2, 3, 139, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr139, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1586479899057838373 : Extra.Classified 1586479899057838373 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 29, 61, 3467, 80207, 1075027] ⟨pr3, pr29, pr61, pr3467, pr80207, pr1075027, trivial⟩ (by decide +kernel)⟩
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr14767 : Nat.Prime 14767 := 
  lucas 3 [2, 3, 23, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1439 : Nat.Prime 1439 := by norm_num
theorem pr24848653 : Nat.Prime 24848653 := 
  lucas 2 [2, 2, 3, 1439, 1439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1439, pr1439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1586588269362013649 : Extra.Classified 1586588269362013649 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [5, 499, 1733, 14767, 24848653] ⟨pr5, pr499, pr1733, pr14767, pr24848653, trivial⟩ (by decide +kernel)⟩
theorem pr2897 : Nat.Prime 2897 := by norm_num
theorem pr17383 : Nat.Prime 17383 := 
  lucas 5 [2, 3, 2897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11831 : Nat.Prime 11831 := 
  lucas 7 [2, 5, 7, 13, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23663 : Nat.Prime 23663 := 
  lucas 5 [2, 11831] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11831, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr42167467 : Nat.Prime 42167467 := 
  lucas 2 [2, 3, 3, 3, 3, 11, 23663] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr11, pr23663, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr528932158100255323 : Nat.Prime 528932158100255323 := 
  lucas 2 [2, 3, 3, 3, 7, 23, 83, 17383, 42167467] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr23, pr83, pr17383, pr42167467, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1586796474300766481 : Extra.Classified 1586796474300766481 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 528932158100255323] ⟨pr3, pr528932158100255323, trivial⟩ (by decide +kernel)⟩
theorem pr10729 : Nat.Prime 10729 := 
  lucas 7 [2, 2, 2, 3, 3, 149] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr149, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr3727341991 : Nat.Prime 3727341991 := 
  lucas 6 [2, 3, 3, 5, 67, 139, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr67, pr139, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7044676362991 : Nat.Prime 7044676362991 := 
  lucas 11 [2, 3, 3, 3, 5, 7, 3727341991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr7, pr3727341991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1587228986669139731 : Extra.Classified 1587228986669139731 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 7, 10729, 7044676362991] ⟨pr3, pr7, pr10729, pr7044676362991, trivial⟩ (by decide +kernel)⟩
theorem pr18041 : Nat.Prime 18041 := 
  lucas 3 [2, 2, 2, 5, 11, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36083 : Nat.Prime 36083 := 
  lucas 2 [2, 18041] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr18041, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr307 : Nat.Prime 307 := by norm_num
theorem pr1322557 : Nat.Prime 1322557 := 
  lucas 2 [2, 2, 3, 307, 359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr307, pr359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr941 : Nat.Prime 941 := by norm_num
theorem pr11090627 : Nat.Prime 11090627 := 
  lucas 2 [2, 71, 83, 941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr71, pr83, pr941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1587794856916749023 : Extra.Classified 1587794856916749023 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 36083, 1322557, 11090627] ⟨pr3, pr36083, pr1322557, pr11090627, trivial⟩ (by decide +kernel)⟩
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr6943421 : Nat.Prime 6943421 := 
  lucas 2 [2, 2, 5, 11, 37, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr11, pr37, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6653 : Nat.Prime 6653 := by norm_num
theorem pr5647 : Nat.Prime 5647 := by norm_num
theorem pr75138983 : Nat.Prime 75138983 := 
  lucas 5 [2, 5647, 6653] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5647, pr6653, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1588642249104166999 : Extra.Classified 1588642249104166999 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 5, 7, 29, 6943421, 75138983] ⟨pr3, pr5, pr7, pr29, pr6943421, pr75138983, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr56393 : Nat.Prime 56393 := 
  lucas 3 [2, 2, 2, 7, 19, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr19, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr112787 : Nat.Prime 112787 := 
  lucas 2 [2, 56393] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr56393, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76695161 : Nat.Prime 76695161 := 
  lucas 6 [2, 2, 2, 5, 17, 112787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr17, pr112787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr153390323 : Nat.Prime 153390323 := 
  lucas 2 [2, 76695161] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr76695161, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr151169 : Nat.Prime 151169 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 1181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr1181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3628057 : Nat.Prime 3628057 := 
  lucas 7 [2, 2, 2, 3, 151169] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr151169, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr609513577 : Nat.Prime 609513577 := 
  lucas 5 [2, 2, 2, 3, 7, 3628057] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr7, pr3628057, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1589389235631562331 : Extra.Classified 1589389235631562331 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [17, 153390323, 609513577] ⟨pr17, pr153390323, pr609513577, trivial⟩ (by decide +kernel)⟩
theorem pr677 : Nat.Prime 677 := by norm_num
theorem pr2663 : Nat.Prime 2663 := by norm_num
theorem pr3499 : Nat.Prime 3499 := by norm_num
theorem pr109097 : Nat.Prime 109097 := 
  lucas 3 [2, 2, 2, 13, 1049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr1049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr252014071 : Nat.Prime 252014071 := 
  lucas 6 [2, 3, 5, 7, 11, 109097] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr109097, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item1589749025887558103 : Extra.Classified 1589749025887558103 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [677, 2663, 3499, 252014071] ⟨pr677, pr2663, pr3499, pr252014071, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [1576140027358250083, 1576219413251548829, 1576341320611031633, 1577075165479820983, 1577135240415168673, 1577174792380398373, 1579242928166066909, 1579276768891140929, 1579802753439496903, 1580396465108337853, 1582798759102263523, 1583812167062658583, 1584096124298944999, 1584343424453435507, 1584466959619715767, 1585423423994789857, 1586479899057838373, 1586588269362013649, 1586796474300766481, 1587228986669139731, 1587794856916749023, 1588642249104166999, 1589389235631562331, 1589749025887558103]
theorem checked : Safe Extra.Classified entries :=
  cons item1576140027358250083 (
  cons item1576219413251548829 (
  cons item1576341320611031633 (
  cons item1577075165479820983 (
  cons item1577135240415168673 (
  cons item1577174792380398373 (
  cons item1579242928166066909 (
  cons item1579276768891140929 (
  cons item1579802753439496903 (
  cons item1580396465108337853 (
  cons item1582798759102263523 (
  cons item1583812167062658583 (
  cons item1584096124298944999 (
  cons item1584343424453435507 (
  cons item1584466959619715767 (
  cons item1585423423994789857 (
  cons item1586479899057838373 (
  cons item1586588269362013649 (
  cons item1586796474300766481 (
  cons item1587228986669139731 (
  cons item1587794856916749023 (
  cons item1588642249104166999 (
  cons item1589389235631562331 (
  cons item1589749025887558103 (nil))))))))))))))))))))))))
end Sieve.Check15b93
