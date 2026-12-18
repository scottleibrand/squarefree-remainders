import Extra
namespace Sieve.Check15b6
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr3359 : Nat.Prime 3359 := by norm_num
theorem pr268721 : Nat.Prime 268721 := 
  lucas 3 [2, 2, 2, 2, 5, 3359] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr3359, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1069 : Nat.Prime 1069 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr16045691 : Nat.Prime 16045691 := 
  lucas 7 [2, 5, 19, 79, 1069] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr19, pr79, pr1069, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr68989026099377 : Nat.Prime 68989026099377 := 
  lucas 3 [2, 2, 2, 2, 268721, 16045691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr268721, pr16045691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr10348353914906551 : Nat.Prime 10348353914906551 := 
  lucas 6 [2, 3, 5, 5, 68989026099377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr68989026099377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item300102263532292027 : Extra.Classified 300102263532292027 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [29, 10348353914906551] ⟨pr29, pr10348353914906551, trivial⟩ (by decide +kernel)⟩
theorem pr2221 : Nat.Prime 2221 := by norm_num
theorem pr13327 : Nat.Prime 13327 := 
  lucas 3 [2, 3, 2221] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2221, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr53309 : Nat.Prime 53309 := 
  lucas 2 [2, 2, 13327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr106619 : Nat.Prime 106619 := 
  lucas 2 [2, 53309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25588561 : Nat.Prime 25588561 := 
  lucas 14 [2, 2, 2, 2, 3, 5, 106619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr106619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr193 : Nat.Prime 193 := by norm_num
theorem pr641 : Nat.Prime 641 := by norm_num
theorem pr1637 : Nat.Prime 1637 := by norm_num
theorem pr11746054499 : Nat.Prime 11746054499 := 
  lucas 2 [2, 29, 193, 641, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr29, pr193, pr641, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item300564632056985941 : Extra.Classified 300564632056985941 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [25588561, 11746054499] ⟨pr25588561, pr11746054499, trivial⟩ (by decide +kernel)⟩
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr347 : Nat.Prime 347 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1787 : Nat.Prime 1787 := by norm_num
theorem pr1190143 : Nat.Prime 1190143 := 
  lucas 5 [2, 3, 3, 37, 1787] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr37, pr1787, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr26183147 : Nat.Prime 26183147 := 
  lucas 2 [2, 11, 1190143] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr1190143, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr545290219423 : Nat.Prime 545290219423 := 
  lucas 5 [2, 3, 3, 13, 89, 26183147] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr13, pr89, pr26183147, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1135294236838687 : Nat.Prime 1135294236838687 := 
  lucas 3 [2, 3, 347, 545290219423] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr347, pr545290219423, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item300852972762252059 : Extra.Classified 300852972762252059 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 53, 1135294236838687] ⟨pr5, pr53, pr1135294236838687, trivial⟩ (by decide +kernel)⟩
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr21401 : Nat.Prime 21401 := 
  lucas 3 [2, 2, 2, 5, 5, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr26921 : Nat.Prime 26921 := 
  lucas 13 [2, 2, 2, 5, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11845241 : Nat.Prime 11845241 := 
  lucas 3 [2, 2, 2, 5, 11, 26921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr11, pr26921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4563000047539 : Nat.Prime 4563000047539 := 
  lucas 2 [2, 3, 3, 21401, 11845241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr21401, pr11845241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item301135188137352689 : Extra.Classified 301135188137352689 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 67, 197, 4563000047539] ⟨pr5, pr67, pr197, pr4563000047539, trivial⟩ (by decide +kernel)⟩
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr11321 : Nat.Prime 11321 := 
  lucas 3 [2, 2, 2, 5, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr22643 : Nat.Prime 22643 := 
  lucas 2 [2, 11321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr229 : Nat.Prime 229 := by norm_num
theorem pr21177207811 : Nat.Prime 21177207811 := 
  lucas 3 [2, 3, 3, 3, 3, 5, 11, 97, 107, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr5, pr11, pr97, pr107, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr635316234331 : Nat.Prime 635316234331 := 
  lucas 2 [2, 3, 5, 21177207811] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr21177207811, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item302094775373095541 : Extra.Classified 302094775373095541 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 7, 22643, 635316234331] ⟨pr3, pr7, pr22643, pr635316234331, trivial⟩ (by decide +kernel)⟩
theorem pr1423 : Nat.Prime 1423 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr41023 : Nat.Prime 41023 := 
  lucas 5 [2, 3, 3, 43, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr82129 : Nat.Prime 82129 := 
  lucas 13 [2, 2, 2, 2, 3, 29, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr29, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9691223 : Nat.Prime 9691223 := 
  lucas 5 [2, 59, 82129] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr59, pr82129, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr58147339 : Nat.Prime 58147339 := 
  lucas 3 [2, 3, 9691223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr9691223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item302101004014627171 : Extra.Classified 302101004014627171 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [89, 1423, 41023, 58147339] ⟨pr89, pr1423, pr41023, pr58147339, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr16651 : Nat.Prime 16651 := 
  lucas 2 [2, 3, 3, 5, 5, 37] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr5, pr37, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr32169733 : Nat.Prime 32169733 := 
  lucas 5 [2, 2, 3, 7, 23, 16651] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr23, pr16651, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr593 : Nat.Prime 593 := by norm_num
theorem pr408993287 : Nat.Prime 408993287 := 
  lucas 5 [2, 13, 41, 593, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr41, pr593, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item302615711356395557 : Extra.Classified 302615711356395557 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [23, 32169733, 408993287] ⟨pr23, pr32169733, pr408993287, trivial⟩ (by decide +kernel)⟩
theorem pr32309 : Nat.Prime 32309 := 
  lucas 2 [2, 2, 41, 197] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr41, pr197, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4483 : Nat.Prime 4483 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr4509899 : Nat.Prime 4509899 := 
  lucas 2 [2, 503, 4483] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr503, pr4483, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr563 : Nat.Prime 563 := by norm_num
theorem pr9455508362189 : Nat.Prime 9455508362189 := 
  lucas 3 [2, 2, 7, 7, 19, 563, 4509899] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr563, pr4509899, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item305498019673964657 : Extra.Classified 305498019673964657 :=
  Or.inl ⟨8, by decide, by decide, by decide, success [32309, 9455508362189] ⟨pr32309, pr9455508362189, trivial⟩ (by decide +kernel)⟩
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr66083 : Nat.Prime 66083 := 
  lucas 2 [2, 19, 37, 47] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr37, pr47, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1613 : Nat.Prime 1613 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr15607 : Nat.Prime 15607 := 
  lucas 3 [2, 3, 3, 3, 17, 17] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr17, pr17, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10269407 : Nat.Prime 10269407 := 
  lucas 5 [2, 7, 47, 15607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr47, pr15607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr21892707766915061 : Nat.Prime 21892707766915061 := 
  lucas 2 [2, 2, 5, 1613, 66083, 10269407] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr1613, pr66083, pr10269407, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr43785415533830123 : Nat.Prime 43785415533830123 := 
  lucas 2 [2, 21892707766915061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr21892707766915061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item306497908736811373 : Extra.Classified 306497908736811373 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [7, 43785415533830123] ⟨pr7, pr43785415533830123, trivial⟩ (by decide +kernel)⟩
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr131 : Nat.Prime 131 := by norm_num
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr52259 : Nat.Prime 52259 := 
  lucas 2 [2, 17, 29, 53] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr29, pr53, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1567771 : Nat.Prime 1567771 := 
  lucas 10 [2, 3, 5, 52259] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr52259, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr38021582293 : Nat.Prime 38021582293 := 
  lucas 11 [2, 2, 3, 43, 47, 1567771] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr43, pr47, pr1567771, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item306804017989753699 : Extra.Classified 306804017989753699 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [31, 131, 1987, 38021582293] ⟨pr31, pr131, pr1987, pr38021582293, trivial⟩ (by decide +kernel)⟩
theorem pr1453 : Nat.Prime 1453 := by norm_num
theorem pr857 : Nat.Prime 857 := by norm_num
theorem pr479 : Nat.Prime 479 := by norm_num
theorem pr103446757 : Nat.Prime 103446757 := 
  lucas 6 [2, 2, 3, 3, 7, 479, 857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr479, pr857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr70502482085239 : Nat.Prime 70502482085239 := 
  lucas 6 [2, 3, 3, 3, 3, 7, 601, 103446757] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr3, pr7, pr601, pr103446757, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307320319409556809 : Extra.Classified 307320319409556809 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 1453, 70502482085239] ⟨pr3, pr1453, pr70502482085239, trivial⟩ (by decide +kernel)⟩
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr11621 : Nat.Prime 11621 := 
  lucas 2 [2, 2, 5, 7, 83] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr83, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr929 : Nat.Prime 929 := by norm_num
theorem pr343694699 : Nat.Prime 343694699 := 
  lucas 2 [2, 113, 929, 1637] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr113, pr929, pr1637, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307404066811687283 : Extra.Classified 307404066811687283 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [3, 5, 7, 733, 11621, 343694699] ⟨pr3, pr5, pr7, pr733, pr11621, pr343694699, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr80849 : Nat.Prime 80849 := 
  lucas 3 [2, 2, 2, 2, 31, 163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr31, pr163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3072263 : Nat.Prime 3072263 := 
  lucas 5 [2, 19, 80849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr80849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1481 : Nat.Prime 1481 := by norm_num
theorem pr263 : Nat.Prime 263 := by norm_num
theorem pr77849 : Nat.Prime 77849 := 
  lucas 3 [2, 2, 2, 37, 263] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr37, pr263, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14296501757 : Nat.Prime 14296501757 := 
  lucas 2 [2, 2, 31, 1481, 77849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr31, pr1481, pr77849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307458293642262641 : Extra.Classified 307458293642262641 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [7, 3072263, 14296501757] ⟨pr7, pr3072263, pr14296501757, trivial⟩ (by decide +kernel)⟩
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr809 : Nat.Prime 809 := by norm_num
theorem pr19417 : Nat.Prime 19417 := 
  lucas 5 [2, 2, 2, 3, 809] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr809, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3547 : Nat.Prime 3547 := by norm_num
theorem pr354701 : Nat.Prime 354701 := 
  lucas 2 [2, 2, 5, 5, 3547] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr3547, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr1041402137 : Nat.Prime 1041402137 := 
  lucas 3 [2, 2, 2, 367, 354701] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr367, pr354701, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr40441810588259 : Nat.Prime 40441810588259 := 
  lucas 2 [2, 19417, 1041402137] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19417, pr1041402137, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307721736766070923 : Extra.Classified 307721736766070923 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 1087, 40441810588259] ⟨pr7, pr1087, pr40441810588259, trivial⟩ (by decide +kernel)⟩
theorem pr3851 : Nat.Prime 3851 := by norm_num
theorem pr4447 : Nat.Prime 4447 := by norm_num
theorem pr22434270071 : Nat.Prime 22434270071 := 
  lucas 11 [2, 5, 131, 3851, 4447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr131, pr3851, pr4447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr448685401421 : Nat.Prime 448685401421 := 
  lucas 3 [2, 2, 5, 22434270071] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr22434270071, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr23680718116197539 : Nat.Prime 23680718116197539 := 
  lucas 2 [2, 11, 2399, 448685401421] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr2399, pr448685401421, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307849335510576199 : Extra.Classified 307849335510576199 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [13, 23680718116197539] ⟨pr13, pr23680718116197539, trivial⟩ (by decide +kernel)⟩
theorem pr1657 : Nat.Prime 1657 := by norm_num
theorem pr21737 : Nat.Prime 21737 := 
  lucas 6 [2, 2, 2, 11, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr11, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr883 : Nat.Prime 883 := by norm_num
theorem pr19427 : Nat.Prime 19427 := 
  lucas 2 [2, 11, 883] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr883, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1689138797 : Nat.Prime 1689138797 := 
  lucas 2 [2, 2, 19427, 21737] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19427, pr21737, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr23647943159 : Nat.Prime 23647943159 := 
  lucas 7 [2, 7, 1689138797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr1689138797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr470215701773557 : Nat.Prime 470215701773557 := 
  lucas 2 [2, 2, 3, 1657, 23647943159] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1657, pr23647943159, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item307991284661680859 : Extra.Classified 307991284661680859 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [5, 131, 470215701773557] ⟨pr5, pr131, pr470215701773557, trivial⟩ (by decide +kernel)⟩
theorem pr2377 : Nat.Prime 2377 := by norm_num
theorem pr323273 : Nat.Prime 323273 := 
  lucas 3 [2, 2, 2, 17, 2377] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr17, pr2377, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2081 : Nat.Prime 2081 := by norm_num
theorem pr55117367 : Nat.Prime 55117367 := 
  lucas 5 [2, 17, 19, 41, 2081] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17, pr19, pr41, pr2081, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr330704203 : Nat.Prime 330704203 := 
  lucas 2 [2, 3, 55117367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr55117367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item308001198411105187 : Extra.Classified 308001198411105187 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [43, 67, 323273, 330704203] ⟨pr43, pr67, pr323273, pr330704203, trivial⟩ (by decide +kernel)⟩
theorem pr6823 : Nat.Prime 6823 := by norm_num
theorem pr84731 : Nat.Prime 84731 := 
  lucas 2 [2, 5, 37, 229] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr37, pr229, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17291 : Nat.Prime 17291 := 
  lucas 6 [2, 5, 7, 13, 19] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr7, pr13, pr19, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr34583 : Nat.Prime 34583 := 
  lucas 5 [2, 17291] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr17291, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25383923 : Nat.Prime 25383923 := 
  lucas 2 [2, 367, 34583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr367, pr34583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item308173818564817787 : Extra.Classified 308173818564817787 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 7, 6823, 84731, 25383923] ⟨pr3, pr7, pr6823, pr84731, pr25383923, trivial⟩ (by decide +kernel)⟩
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr7229 : Nat.Prime 7229 := by norm_num
theorem pr227 : Nat.Prime 227 := by norm_num
theorem pr25439 : Nat.Prime 25439 := 
  lucas 7 [2, 7, 23, 79] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr7, pr23, pr79, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr57746531 : Nat.Prime 57746531 := 
  lucas 2 [2, 5, 227, 25439] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr227, pr25439, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item308304533550283321 : Extra.Classified 308304533550283321 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 13, 29, 653, 7229, 57746531] ⟨pr3, pr13, pr29, pr653, pr7229, pr57746531, trivial⟩ (by decide +kernel)⟩
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1789 : Nat.Prime 1789 := by norm_num
theorem pr17891 : Nat.Prime 17891 := 
  lucas 2 [2, 5, 1789] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1789, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3659 : Nat.Prime 3659 := by norm_num
theorem pr73181 : Nat.Prime 73181 := 
  lucas 2 [2, 2, 5, 3659] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr3659, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr523 : Nat.Prime 523 := by norm_num
theorem pr126532729879 : Nat.Prime 126532729879 := 
  lucas 3 [2, 3, 19, 29, 523, 73181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr29, pr523, pr73181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item310140198626330909 : Extra.Classified 310140198626330909 :=
  Or.inl ⟨4, by decide, by decide, by decide, success [137, 17891, 126532729879] ⟨pr137, pr17891, pr126532729879, trivial⟩ (by decide +kernel)⟩
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr223 : Nat.Prime 223 := by norm_num
theorem pr1713979 : Nat.Prime 1713979 := 
  lucas 2 [2, 3, 3, 7, 61, 223] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr7, pr61, pr223, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5527 : Nat.Prime 5527 := by norm_num
theorem pr99487 : Nat.Prime 99487 := 
  lucas 3 [2, 3, 3, 5527] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5527, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190418119 : Nat.Prime 190418119 := 
  lucas 3 [2, 3, 11, 29, 99487] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr99487, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item310380396983411483 : Extra.Classified 310380396983411483 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 317, 1713979, 190418119] ⟨pr3, pr317, pr1713979, pr190418119, trivial⟩ (by decide +kernel)⟩
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr15791 : Nat.Prime 15791 := 
  lucas 29 [2, 5, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31583 : Nat.Prime 31583 := 
  lucas 5 [2, 15791] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr15791, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1471 : Nat.Prime 1471 := by norm_num
theorem pr76493 : Nat.Prime 76493 := 
  lucas 2 [2, 2, 13, 1471] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr1471, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr337 : Nat.Prime 337 := by norm_num
theorem pr642997 : Nat.Prime 642997 := 
  lucas 2 [2, 2, 3, 3, 53, 337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr53, pr337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9836953904201 : Nat.Prime 9836953904201 := 
  lucas 3 [2, 2, 2, 5, 5, 76493, 642997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr76493, pr642997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item310680515156384279 : Extra.Classified 310680515156384279 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [31583, 9836953904201] ⟨pr31583, pr9836953904201, trivial⟩ (by decide +kernel)⟩
theorem pr773 : Nat.Prime 773 := by norm_num
theorem pr811 : Nat.Prime 811 := by norm_num
theorem pr13933 : Nat.Prime 13933 := 
  lucas 2 [2, 2, 3, 3, 3, 3, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr3, pr3, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr10350491309 : Nat.Prime 10350491309 := 
  lucas 2 [2, 2, 229, 811, 13933] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr229, pr811, pr13933, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr403917572842417 : Nat.Prime 403917572842417 := 
  lucas 5 [2, 2, 2, 2, 3, 3, 271, 10350491309] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr271, pr10350491309, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item312228283807188373 : Extra.Classified 312228283807188373 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [773, 403917572842417] ⟨pr773, pr403917572842417, trivial⟩ (by decide +kernel)⟩
theorem pr1139087 : Nat.Prime 1139087 := 
  lucas 5 [2, 13, 193, 227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr193, pr227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr109 : Nat.Prime 109 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr11261 : Nat.Prime 11261 := 
  lucas 2 [2, 2, 5, 563] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr563, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr274106545987 : Nat.Prime 274106545987 := 
  lucas 2 [2, 3, 7, 13, 109, 409, 11261] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr13, pr109, pr409, pr11261, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item312231203148695917 : Extra.Classified 312231203148695917 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [1139087, 274106545987] ⟨pr1139087, pr274106545987, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [300102263532292027, 300564632056985941, 300852972762252059, 301135188137352689, 302094775373095541, 302101004014627171, 302615711356395557, 305498019673964657, 306497908736811373, 306804017989753699, 307320319409556809, 307404066811687283, 307458293642262641, 307721736766070923, 307849335510576199, 307991284661680859, 308001198411105187, 308173818564817787, 308304533550283321, 310140198626330909, 310380396983411483, 310680515156384279, 312228283807188373, 312231203148695917]
theorem checked : Safe Extra.Classified entries :=
  cons item300102263532292027 (
  cons item300564632056985941 (
  cons item300852972762252059 (
  cons item301135188137352689 (
  cons item302094775373095541 (
  cons item302101004014627171 (
  cons item302615711356395557 (
  cons item305498019673964657 (
  cons item306497908736811373 (
  cons item306804017989753699 (
  cons item307320319409556809 (
  cons item307404066811687283 (
  cons item307458293642262641 (
  cons item307721736766070923 (
  cons item307849335510576199 (
  cons item307991284661680859 (
  cons item308001198411105187 (
  cons item308173818564817787 (
  cons item308304533550283321 (
  cons item310140198626330909 (
  cons item310380396983411483 (
  cons item310680515156384279 (
  cons item312228283807188373 (
  cons item312231203148695917 (nil))))))))))))))))))))))))
end Sieve.Check15b6
