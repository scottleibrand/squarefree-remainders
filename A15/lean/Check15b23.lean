import Extra
namespace Sieve.Check15b23
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr17929 : Nat.Prime 17929 := 
  lucas 11 [2, 2, 2, 3, 3, 3, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr285608971 : Nat.Prime 285608971 := 
  lucas 2 [2, 3, 3, 3, 5, 59, 17929] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr5, pr59, pr17929, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr10627 : Nat.Prime 10627 := 
  lucas 5 [2, 3, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3301 : Nat.Prime 3301 := by norm_num
theorem pr631435087 : Nat.Prime 631435087 := 
  lucas 3 [2, 3, 3, 3301, 10627] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3301, pr10627, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item541030576354100527 : Extra.Classified 541030576354100527 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 285608971, 631435087] ⟨pr3, pr285608971, pr631435087, trivial⟩ (by decide +kernel)⟩
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr1527061 : Nat.Prime 1527061 := 
  lucas 6 [2, 2, 3, 5, 31, 821] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr31, pr821, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr1200889 : Nat.Prime 1200889 := 
  lucas 22 [2, 2, 2, 3, 3, 13, 1283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr1283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr228168911 : Nat.Prime 228168911 := 
  lucas 11 [2, 5, 19, 1200889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr1200889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2090567072403427 : Nat.Prime 2090567072403427 := 
  lucas 3 [2, 3, 1527061, 228168911] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1527061, pr228168911, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item541456871752491689 : Extra.Classified 541456871752491689 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [7, 37, 2090567072403427] ⟨pr7, pr37, pr2090567072403427, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr1876481 : Nat.Prime 1876481 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr13154131811 : Nat.Prime 13154131811 := 
  lucas 6 [2, 5, 701, 1876481] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr701, pr1876481, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1999428035273 : Nat.Prime 1999428035273 := 
  lucas 3 [2, 2, 2, 19, 13154131811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr19, pr13154131811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr13556122079150941 : Nat.Prime 13556122079150941 := 
  lucas 6 [2, 2, 3, 5, 113, 1999428035273] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr113, pr1999428035273, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr542244883166037641 : Nat.Prime 542244883166037641 := 
  lucas 6 [2, 2, 2, 5, 13556122079150941] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr13556122079150941, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item542244883166037643 : Extra.Classified 542244883166037643 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [542244883166037641] ⟨pr542244883166037641, trivial⟩ (by decide +kernel)⟩
theorem pr1723 : Nat.Prime 1723 := by norm_num
theorem pr482441 : Nat.Prime 482441 := 
  lucas 3 [2, 2, 2, 5, 7, 1723] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr1723, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr44384573 : Nat.Prime 44384573 := 
  lucas 3 [2, 2, 23, 482441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr23, pr482441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1331537191 : Nat.Prime 1331537191 := 
  lucas 3 [2, 3, 5, 44384573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr44384573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr22721 : Nat.Prime 22721 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 5, 71] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr5, pr71, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr681631 : Nat.Prime 681631 := 
  lucas 11 [2, 3, 5, 22721] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr22721, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr36304681081540841 : Nat.Prime 36304681081540841 := 
  lucas 3 [2, 2, 2, 5, 681631, 1331537191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr681631, pr1331537191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item544570216223112623 : Extra.Classified 544570216223112623 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 36304681081540841] ⟨pr3, pr5, pr36304681081540841, trivial⟩ (by decide +kernel)⟩
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr2389 : Nat.Prime 2389 := by norm_num
theorem pr95561 : Nat.Prime 95561 := 
  lucas 3 [2, 2, 2, 5, 2389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr2389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr288181 : Nat.Prime 288181 := 
  lucas 10 [2, 2, 3, 3, 5, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17783649511 : Nat.Prime 17783649511 := 
  lucas 3 [2, 3, 5, 11, 11, 17, 288181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr11, pr11, pr17, pr288181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item545514889225539487 : Extra.Classified 545514889225539487 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 107, 95561, 17783649511] ⟨pr3, pr107, pr95561, pr17783649511, trivial⟩ (by decide +kernel)⟩
theorem pr9613 : Nat.Prime 9613 := by norm_num
theorem pr3049 : Nat.Prime 3049 := by norm_num
theorem pr219529 : Nat.Prime 219529 := 
  lucas 11 [2, 2, 2, 3, 3, 3049] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr3049, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1201 : Nat.Prime 1201 := by norm_num
theorem pr7687 : Nat.Prime 7687 := by norm_num
theorem pr36928349 : Nat.Prime 36928349 := 
  lucas 2 [2, 2, 1201, 7687] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr1201, pr7687, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item545517607817144839 : Extra.Classified 545517607817144839 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 9613, 219529, 36928349] ⟨pr7, pr9613, pr219529, pr36928349, trivial⟩ (by decide +kernel)⟩
theorem pr9473 : Nat.Prime 9473 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr35509 : Nat.Prime 35509 := 
  lucas 2 [2, 2, 3, 11, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6761 : Nat.Prime 6761 := by norm_num
theorem pr7964459 : Nat.Prime 7964459 := 
  lucas 2 [2, 19, 31, 6761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr31, pr6761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95573509 : Nat.Prime 95573509 := 
  lucas 2 [2, 2, 3, 7964459] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7964459, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item546528019213015337 : Extra.Classified 546528019213015337 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [17, 9473, 35509, 95573509] ⟨pr17, pr9473, pr35509, pr95573509, trivial⟩ (by decide +kernel)⟩
theorem pr7253 : Nat.Prime 7253 := by norm_num
theorem pr389 : Nat.Prime 389 := by norm_num
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr25137181 : Nat.Prime 25137181 := 
  lucas 2 [2, 2, 3, 3, 5, 359, 389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr359, pr389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr364639947587 : Nat.Prime 364639947587 := 
  lucas 2 [2, 7253, 25137181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7253, pr25137181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr37493 : Nat.Prime 37493 := 
  lucas 2 [2, 2, 7, 13, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr546857822195175641 : Nat.Prime 546857822195175641 := 
  lucas 3 [2, 2, 2, 5, 37493, 364639947587] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr37493, pr364639947587, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item546857822195175649 : Extra.Classified 546857822195175649 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [546857822195175641] ⟨pr546857822195175641, trivial⟩ (by decide +kernel)⟩
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr1181 : Nat.Prime 1181 := by norm_num
theorem pr5231 : Nat.Prime 5231 := by norm_num
theorem pr247112441 : Nat.Prime 247112441 := 
  lucas 3 [2, 2, 2, 5, 1181, 5231] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr1181, pr5231, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr661 : Nat.Prime 661 := by norm_num
theorem pr5226922352033 : Nat.Prime 5226922352033 := 
  lucas 3 [2, 2, 2, 2, 2, 661, 247112441] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr661, pr247112441, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr49718485412537897 : Nat.Prime 49718485412537897 := 
  lucas 3 [2, 2, 2, 29, 41, 5226922352033] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr29, pr41, pr5226922352033, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item546903339537917891 : Extra.Classified 546903339537917891 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [11, 49718485412537897] ⟨pr11, pr49718485412537897, trivial⟩ (by decide +kernel)⟩
theorem pr315349 : Nat.Prime 315349 := 
  lucas 6 [2, 2, 3, 11, 2389] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr2389, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1207155973 : Nat.Prime 1207155973 := 
  lucas 5 [2, 2, 3, 11, 29, 315349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr11, pr29, pr315349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1513773590143 : Nat.Prime 1513773590143 := 
  lucas 5 [2, 3, 11, 19, 1207155973] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr19, pr1207155973, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1141385286967823 : Nat.Prime 1141385286967823 := 
  lucas 5 [2, 13, 29, 1513773590143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr29, pr1513773590143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109572987548911009 : Nat.Prime 109572987548911009 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 1141385286967823] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr1141385286967823, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item547864937744563237 : Extra.Classified 547864937744563237 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 109572987548911009] ⟨pr5, pr109572987548911009, trivial⟩ (by decide +kernel)⟩
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr16405351 : Nat.Prime 16405351 := 
  lucas 7 [2, 3, 5, 5, 13, 47, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr13, pr47, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr32646648491 : Nat.Prime 32646648491 := 
  lucas 2 [2, 5, 199, 16405351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr199, pr16405351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item548948791198728281 : Extra.Classified 548948791198728281 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 71, 89, 887, 32646648491] ⟨pr3, pr71, pr89, pr887, pr32646648491, trivial⟩ (by decide +kernel)⟩
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr9547 : Nat.Prime 9547 := by norm_num
theorem pr57283 : Nat.Prime 57283 := 
  lucas 2 [2, 3, 9547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4492705691 : Nat.Prime 4492705691 := 
  lucas 2 [2, 5, 11, 23, 31, 57283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr23, pr31, pr57283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37612932045053 : Nat.Prime 37612932045053 := 
  lucas 2 [2, 2, 7, 13, 23, 4492705691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr13, pr23, pr4492705691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item549035969061638657 : Extra.Classified 549035969061638657 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [11, 1327, 37612932045053] ⟨pr11, pr1327, pr37612932045053, trivial⟩ (by decide +kernel)⟩
theorem pr1129 : Nat.Prime 1129 := by norm_num
theorem pr2617 : Nat.Prime 2617 := by norm_num
theorem pr5051 : Nat.Prime 5051 := by norm_num
theorem pr105747737 : Nat.Prime 105747737 := 
  lucas 3 [2, 2, 2, 2617, 5051] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2617, pr5051, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1878079809121 : Nat.Prime 1878079809121 := 
  lucas 7 [2, 2, 2, 2, 2, 3, 5, 37, 105747737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr37, pr105747737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item549171195064880987 : Extra.Classified 549171195064880987 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [7, 37, 1129, 1878079809121] ⟨pr7, pr37, pr1129, pr1878079809121, trivial⟩ (by decide +kernel)⟩
theorem pr3329 : Nat.Prime 3329 := by norm_num
theorem pr30577 : Nat.Prime 30577 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9356563 : Nat.Prime 9356563 := 
  lucas 13 [2, 3, 3, 17, 30577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr17, pr30577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr33028817095009 : Nat.Prime 33028817095009 := 
  lucas 13 [2, 2, 2, 2, 2, 3, 3, 7, 17, 103, 9356563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr7, pr17, pr103, pr9356563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item549764660546424821 : Extra.Classified 549764660546424821 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [5, 3329, 33028817095009] ⟨pr5, pr3329, pr33028817095009, trivial⟩ (by decide +kernel)⟩
theorem pr1229 : Nat.Prime 1229 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr4909 : Nat.Prime 4909 := by norm_num
theorem pr2421469498961 : Nat.Prime 2421469498961 := 
  lucas 6 [2, 2, 2, 2, 5, 29, 173, 1229, 4909] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr29, pr173, pr1229, pr4909, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr891100775617649 : Nat.Prime 891100775617649 := 
  lucas 3 [2, 2, 2, 2, 23, 2421469498961] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr23, pr2421469498961, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1782201551235299 : Nat.Prime 1782201551235299 := 
  lucas 2 [2, 891100775617649] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr891100775617649, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item550700279331707423 : Extra.Classified 550700279331707423 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 103, 1782201551235299] ⟨pr3, pr103, pr1782201551235299, trivial⟩ (by decide +kernel)⟩
theorem pr70841 : Nat.Prime 70841 := 
  lucas 3 [2, 2, 2, 5, 7, 11, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr11, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr850093 : Nat.Prime 850093 := 
  lucas 2 [2, 2, 3, 70841] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr70841, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1729089163 : Nat.Prime 1729089163 := 
  lucas 2 [2, 3, 3, 113, 850093] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr113, pr850093, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr27883 : Nat.Prime 27883 := 
  lucas 3 [2, 3, 3, 1549] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1549, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr111533 : Nat.Prime 111533 := 
  lucas 2 [2, 2, 27883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr27883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr385701003233759 : Nat.Prime 385701003233759 := 
  lucas 11 [2, 111533, 1729089163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr111533, pr1729089163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4628412038805109 : Nat.Prime 4628412038805109 := 
  lucas 6 [2, 2, 3, 385701003233759] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr385701003233759, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item550781032617808483 : Extra.Classified 550781032617808483 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 17, 4628412038805109] ⟨pr7, pr17, pr4628412038805109, trivial⟩ (by decide +kernel)⟩
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr4937 : Nat.Prime 4937 := by norm_num
theorem pr217229 : Nat.Prime 217229 := 
  lucas 2 [2, 2, 11, 4937] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr4937, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr434459 : Nat.Prime 434459 := 
  lucas 2 [2, 217229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr217229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1289 : Nat.Prime 1289 := by norm_num
theorem pr18047 : Nat.Prime 18047 := 
  lucas 5 [2, 7, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1768607 : Nat.Prime 1768607 := 
  lucas 7 [2, 7, 7, 18047] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr7, pr18047, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr788365296556939 : Nat.Prime 788365296556939 := 
  lucas 2 [2, 3, 3, 3, 19, 434459, 1768607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr19, pr434459, pr1768607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item551067342293302409 : Extra.Classified 551067342293302409 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 233, 788365296556939] ⟨pr3, pr233, pr788365296556939, trivial⟩ (by decide +kernel)⟩
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr181 : Nat.Prime 181 := by norm_num
theorem pr21954577 : Nat.Prime 21954577 := 
  lucas 5 [2, 2, 2, 2, 3, 7, 19, 19, 181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr7, pr19, pr19, pr181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16992842599 : Nat.Prime 16992842599 := 
  lucas 13 [2, 3, 3, 43, 21954577] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr21954577, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2947068691944571 : Nat.Prime 2947068691944571 := 
  lucas 2 [2, 3, 3, 5, 41, 47, 16992842599] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr41, pr47, pr16992842599, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item551101845393634781 : Extra.Classified 551101845393634781 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [11, 17, 2947068691944571] ⟨pr11, pr17, pr2947068691944571, trivial⟩ (by decide +kernel)⟩
theorem pr3767 : Nat.Prime 3767 := by norm_num
theorem pr2791 : Nat.Prime 2791 := by norm_num
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr21139 : Nat.Prime 21139 := 
  lucas 2 [2, 3, 13, 271] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr271, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1226063 : Nat.Prime 1226063 := 
  lucas 5 [2, 29, 21139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr21139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr509 : Nat.Prime 509 := by norm_num
theorem pr48769515003917 : Nat.Prime 48769515003917 := 
  lucas 2 [2, 2, 7, 509, 2791, 1226063] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr509, pr2791, pr1226063, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item551144289059266529 : Extra.Classified 551144289059266529 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 3767, 48769515003917] ⟨pr3, pr3767, pr48769515003917, trivial⟩ (by decide +kernel)⟩
theorem pr15991 : Nat.Prime 15991 := 
  lucas 12 [2, 3, 5, 13, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr13, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr95947 : Nat.Prime 95947 := 
  lucas 2 [2, 3, 15991] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr15991, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26865161 : Nat.Prime 26865161 := 
  lucas 3 [2, 2, 2, 5, 7, 95947] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr7, pr95947, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr521 : Nat.Prime 521 := by norm_num
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr62603 : Nat.Prime 62603 := 
  lucas 2 [2, 113, 277] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr277, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr978484891 : Nat.Prime 978484891 := 
  lucas 10 [2, 3, 5, 521, 62603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr521, pr62603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item552030236788431487 : Extra.Classified 552030236788431487 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [3, 7, 26865161, 978484891] ⟨pr3, pr7, pr26865161, pr978484891, trivial⟩ (by decide +kernel)⟩
theorem pr127 : Nat.Prime 127 := by norm_num
theorem pr25147 : Nat.Prime 25147 := 
  lucas 2 [2, 3, 3, 11, 127] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr127, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr827 : Nat.Prime 827 := by norm_num
theorem pr11579 : Nat.Prime 11579 := 
  lucas 2 [2, 7, 827] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr827, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277897 : Nat.Prime 277897 := 
  lucas 15 [2, 2, 2, 3, 11579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr11579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr16118027 : Nat.Prime 16118027 := 
  lucas 2 [2, 29, 277897] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr277897, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2477 : Nat.Prime 2477 := by norm_num
theorem pr341827 : Nat.Prime 341827 := 
  lucas 2 [2, 3, 23, 2477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr23, pr2477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11019153630659 : Nat.Prime 11019153630659 := 
  lucas 2 [2, 341827, 16118027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr341827, pr16118027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr554197312700363747 : Nat.Prime 554197312700363747 := 
  lucas 2 [2, 25147, 11019153630659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr25147, pr11019153630659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item554197312700371939 : Extra.Classified 554197312700371939 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [554197312700363747] ⟨pr554197312700363747, trivial⟩ (by decide +kernel)⟩
theorem pr2357 : Nat.Prime 2357 := by norm_num
theorem pr3583 : Nat.Prime 3583 := by norm_num
theorem pr1361 : Nat.Prime 1361 := by norm_num
theorem pr163321 : Nat.Prime 163321 := 
  lucas 26 [2, 2, 2, 3, 5, 1361] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr1361, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3131843497 : Nat.Prime 3131843497 := 
  lucas 5 [2, 2, 2, 3, 17, 47, 163321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr47, pr163321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item555425400676926271 : Extra.Classified 555425400676926271 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 7, 2357, 3583, 3131843497] ⟨pr3, pr7, pr2357, pr3583, pr3131843497, trivial⟩ (by decide +kernel)⟩
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr2562533 : Nat.Prime 2562533 := 
  lucas 2 [2, 2, 7, 71, 1289] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr71, pr1289, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2511282341 : Nat.Prime 2511282341 := 
  lucas 3 [2, 2, 5, 7, 7, 2562533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr2562533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5022564683 : Nat.Prime 5022564683 := 
  lucas 2 [2, 2511282341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2511282341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5813 : Nat.Prime 5813 := by norm_num
theorem pr350354022027349 : Nat.Prime 350354022027349 := 
  lucas 2 [2, 2, 3, 5813, 5022564683] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5813, pr5022564683, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item556712541001457689 : Extra.Classified 556712541001457689 :=
  Or.inl ⟨7, by decide, by decide, by decide, success [7, 227, 350354022027349] ⟨pr7, pr227, pr350354022027349, trivial⟩ (by decide +kernel)⟩
theorem pr116533 : Nat.Prime 116533 := 
  lucas 2 [2, 2, 3, 3, 3, 13, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr13, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr23539667 : Nat.Prime 23539667 := 
  lucas 2 [2, 101, 116533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr101, pr116533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66497971 : Nat.Prime 66497971 := 
  lucas 3 [2, 3, 5, 7, 11, 11, 2617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr11, pr11, pr2617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item558826413385089557 : Extra.Classified 558826413385089557 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 17, 23539667, 66497971] ⟨pr3, pr7, pr17, pr23539667, pr66497971, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [541030576354100527, 541456871752491689, 542244883166037643, 544570216223112623, 545514889225539487, 545517607817144839, 546528019213015337, 546857822195175649, 546903339537917891, 547864937744563237, 548948791198728281, 549035969061638657, 549171195064880987, 549764660546424821, 550700279331707423, 550781032617808483, 551067342293302409, 551101845393634781, 551144289059266529, 552030236788431487, 554197312700371939, 555425400676926271, 556712541001457689, 558826413385089557]
theorem checked : Safe Extra.Classified entries :=
  cons item541030576354100527 (
  cons item541456871752491689 (
  cons item542244883166037643 (
  cons item544570216223112623 (
  cons item545514889225539487 (
  cons item545517607817144839 (
  cons item546528019213015337 (
  cons item546857822195175649 (
  cons item546903339537917891 (
  cons item547864937744563237 (
  cons item548948791198728281 (
  cons item549035969061638657 (
  cons item549171195064880987 (
  cons item549764660546424821 (
  cons item550700279331707423 (
  cons item550781032617808483 (
  cons item551067342293302409 (
  cons item551101845393634781 (
  cons item551144289059266529 (
  cons item552030236788431487 (
  cons item554197312700371939 (
  cons item555425400676926271 (
  cons item556712541001457689 (
  cons item558826413385089557 (nil))))))))))))))))))))))))
end Sieve.Check15b23
