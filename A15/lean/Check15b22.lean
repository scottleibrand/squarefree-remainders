import Extra
namespace Sieve.Check15b22
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr35801 : Nat.Prime 35801 := 
  lucas 3 [2, 2, 2, 5, 5, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr39953917 : Nat.Prime 39953917 := 
  lucas 5 [2, 2, 3, 3, 31, 35801] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr31, pr35801, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr66882857059 : Nat.Prime 66882857059 := 
  lucas 2 [2, 3, 3, 3, 31, 39953917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr31, pr39953917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr790421604723263 : Nat.Prime 790421604723263 := 
  lucas 5 [2, 19, 311, 66882857059] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr19, pr311, pr66882857059, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item525630367140969899 : Extra.Classified 525630367140969899 :=
  Or.inl ⟨2, by decide, by decide, by decide, success [5, 7, 19, 790421604723263] ⟨pr5, pr7, pr19, pr790421604723263, trivial⟩ (by decide +kernel)⟩
theorem pr2027 : Nat.Prime 2027 := by norm_num
theorem pr12163 : Nat.Prime 12163 := 
  lucas 5 [2, 3, 2027] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2027, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr194609 : Nat.Prime 194609 := 
  lucas 3 [2, 2, 2, 2, 12163] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr12163, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr29761 : Nat.Prime 29761 := 
  lucas 17 [2, 2, 2, 2, 2, 2, 3, 5, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr5, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr409 : Nat.Prime 409 := by norm_num
theorem pr900551670017 : Nat.Prime 900551670017 := 
  lucas 3 [2, 2, 2, 2, 2, 2, 2, 2, 17, 17, 409, 29761] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr17, pr17, pr409, pr29761, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item525766379851015123 : Extra.Classified 525766379851015123 :=
  Or.inl ⟨6, by decide, by decide, by decide, success [3, 194609, 900551670017] ⟨pr3, pr194609, pr900551670017, trivial⟩ (by decide +kernel)⟩
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr12994481 : Nat.Prime 12994481 := 
  lucas 7 [2, 2, 2, 2, 5, 19, 83, 103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr5, pr19, pr83, pr103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr283 : Nat.Prime 283 := by norm_num
theorem pr23773 : Nat.Prime 23773 := 
  lucas 5 [2, 2, 3, 7, 283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr103555189 : Nat.Prime 103555189 := 
  lucas 6 [2, 2, 3, 3, 11, 11, 23773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr11, pr11, pr23773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item526147560941558467 : Extra.Classified 526147560941558467 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [17, 23, 12994481, 103555189] ⟨pr17, pr23, pr12994481, pr103555189, trivial⟩ (by decide +kernel)⟩
theorem pr359 : Nat.Prime 359 := by norm_num
theorem pr653 : Nat.Prime 653 := by norm_num
theorem pr8839 : Nat.Prime 8839 := by norm_num
theorem pr659 : Nat.Prime 659 := by norm_num
theorem pr1607 : Nat.Prime 1607 := by norm_num
theorem pr149769854513 : Nat.Prime 149769854513 := 
  lucas 3 [2, 2, 2, 2, 659, 1607, 8839] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr659, pr1607, pr8839, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item526651465258785773 : Extra.Classified 526651465258785773 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 5, 359, 653, 149769854513] ⟨pr3, pr5, pr359, pr653, pr149769854513, trivial⟩ (by decide +kernel)⟩
theorem pr241 : Nat.Prime 241 := by norm_num
theorem pr60733 : Nat.Prime 60733 := 
  lucas 2 [2, 2, 3, 3, 7, 241] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr241, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr197 : Nat.Prime 197 := by norm_num
theorem pr23928803 : Nat.Prime 23928803 := 
  lucas 2 [2, 197, 60733] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr197, pr60733, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr277 : Nat.Prime 277 := by norm_num
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr128377 : Nat.Prime 128377 := 
  lucas 5 [2, 2, 2, 3, 3, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr527569470084621941 : Nat.Prime 527569470084621941 := 
  lucas 2 [2, 2, 5, 31, 277, 128377, 23928803] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr31, pr277, pr128377, pr23928803, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item527569470084621973 : Extra.Classified 527569470084621973 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [527569470084621941] ⟨pr527569470084621941, trivial⟩ (by decide +kernel)⟩
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr1193 : Nat.Prime 1193 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr443 : Nat.Prime 443 := by norm_num
theorem pr77415475339 : Nat.Prime 77415475339 := 
  lucas 2 [2, 3, 3, 19, 31, 53, 311, 443] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr19, pr31, pr53, pr311, pr443, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item527633610459766483 : Extra.Classified 527633610459766483 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [29, 197, 1193, 77415475339] ⟨pr29, pr197, pr1193, pr77415475339, trivial⟩ (by decide +kernel)⟩
theorem pr5939 : Nat.Prime 5939 := by norm_num
theorem pr20596453 : Nat.Prime 20596453 := 
  lucas 2 [2, 2, 3, 17, 17, 5939] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr17, pr17, pr5939, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4691 : Nat.Prime 4691 := by norm_num
theorem pr37529 : Nat.Prime 37529 := 
  lucas 3 [2, 2, 2, 4691] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr4691, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr450349 : Nat.Prime 450349 := 
  lucas 6 [2, 2, 3, 37529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr37529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25642872061 : Nat.Prime 25642872061 := 
  lucas 2 [2, 2, 3, 5, 13, 73, 450349] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr13, pr73, pr450349, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item528152209189400657 : Extra.Classified 528152209189400657 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [20596453, 25642872061] ⟨pr20596453, pr25642872061, trivial⟩ (by decide +kernel)⟩
theorem pr2917 : Nat.Prime 2917 := by norm_num
theorem pr70009 : Nat.Prime 70009 := 
  lucas 19 [2, 2, 2, 3, 2917] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr2917, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr280037 : Nat.Prime 280037 := 
  lucas 2 [2, 2, 70009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr70009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr853 : Nat.Prime 853 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr10926931 : Nat.Prime 10926931 := 
  lucas 2 [2, 3, 5, 7, 61, 853] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr61, pr853, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item529177704391831223 : Extra.Classified 529177704391831223 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [23, 73, 103, 280037, 10926931] ⟨pr23, pr73, pr103, pr280037, pr10926931, trivial⟩ (by decide +kernel)⟩
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr4337 : Nat.Prime 4337 := by norm_num
theorem pr16480601 : Nat.Prime 16480601 := 
  lucas 3 [2, 2, 2, 5, 5, 19, 4337] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr5, pr5, pr19, pr4337, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr18846753846773 : Nat.Prime 18846753846773 := 
  lucas 3 [2, 2, 19, 41, 367, 16480601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr41, pr367, pr16480601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr75688563448640369 : Nat.Prime 75688563448640369 := 
  lucas 3 [2, 2, 2, 2, 251, 18846753846773] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr251, pr18846753846773, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item529819944140482591 : Extra.Classified 529819944140482591 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 75688563448640369] ⟨pr7, pr75688563448640369, trivial⟩ (by decide +kernel)⟩
theorem pr1667 : Nat.Prime 1667 := by norm_num
theorem pr40009 : Nat.Prime 40009 := 
  lucas 11 [2, 2, 2, 3, 1667] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr1667, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1920433 : Nat.Prime 1920433 := 
  lucas 10 [2, 2, 2, 2, 3, 40009] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr40009, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr2267 : Nat.Prime 2267 := by norm_num
theorem pr154157 : Nat.Prime 154157 := 
  lucas 2 [2, 2, 17, 2267] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr2267, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137199731 : Nat.Prime 137199731 := 
  lucas 2 [2, 5, 89, 154157] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr89, pr154157, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1097597849 : Nat.Prime 1097597849 := 
  lucas 3 [2, 2, 2, 137199731] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr137199731, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr13171174189 : Nat.Prime 13171174189 := 
  lucas 6 [2, 2, 3, 1097597849] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1097597849, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item531181508787384673 : Extra.Classified 531181508787384673 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 1920433, 13171174189] ⟨pr3, pr7, pr1920433, pr13171174189, trivial⟩ (by decide +kernel)⟩
theorem pr1879 : Nat.Prime 1879 := by norm_num
theorem pr146563 : Nat.Prime 146563 := 
  lucas 2 [2, 3, 13, 1879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr13, pr1879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1061 : Nat.Prime 1061 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr926351 : Nat.Prime 926351 := 
  lucas 31 [2, 5, 5, 97, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr97, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1208915845531 : Nat.Prime 1208915845531 := 
  lucas 7 [2, 3, 5, 41, 1061, 926351] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr41, pr1061, pr926351, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item531546999205680371 : Extra.Classified 531546999205680371 :=
  Or.inl ⟨9, by decide, by decide, by decide, success [3, 146563, 1208915845531] ⟨pr3, pr146563, pr1208915845531, trivial⟩ (by decide +kernel)⟩
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr797 : Nat.Prime 797 := by norm_num
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr26879 : Nat.Prime 26879 := 
  lucas 13 [2, 89, 151] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr89, pr151, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1182677 : Nat.Prime 1182677 := 
  lucas 2 [2, 2, 11, 26879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr26879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499 : Nat.Prime 499 := by norm_num
theorem pr1327 : Nat.Prime 1327 := by norm_num
theorem pr2648693 : Nat.Prime 2648693 := 
  lucas 2 [2, 2, 499, 1327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr499, pr1327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item531784530455782529 : Extra.Classified 531784530455782529 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [3, 71, 797, 1182677, 2648693] ⟨pr3, pr71, pr797, pr1182677, pr2648693, trivial⟩ (by decide +kernel)⟩
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr46093 : Nat.Prime 46093 := 
  lucas 2 [2, 2, 3, 23, 167] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr23, pr167, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1987 : Nat.Prime 1987 := by norm_num
theorem pr11923 : Nat.Prime 11923 := 
  lucas 5 [2, 3, 1987] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr1987, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr190769 : Nat.Prime 190769 := 
  lucas 3 [2, 2, 2, 2, 11923] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr11923, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101 : Nat.Prime 101 := by norm_num
theorem pr21211 : Nat.Prime 21211 := 
  lucas 2 [2, 3, 5, 7, 101] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr7, pr101, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr8654089 : Nat.Prime 8654089 := 
  lucas 14 [2, 2, 2, 3, 17, 21211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr17, pr21211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item532674829899801283 : Extra.Classified 532674829899801283 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [7, 46093, 190769, 8654089] ⟨pr7, pr46093, pr190769, pr8654089, trivial⟩ (by decide +kernel)⟩
theorem pr1733 : Nat.Prime 1733 := by norm_num
theorem pr10753 : Nat.Prime 10753 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr7, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr172049 : Nat.Prime 172049 := 
  lucas 3 [2, 2, 2, 2, 10753] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr10753, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr647 : Nat.Prime 647 := by norm_num
theorem pr43997 : Nat.Prime 43997 := 
  lucas 2 [2, 2, 17, 647] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr17, pr647, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr879941 : Nat.Prime 879941 := 
  lucas 3 [2, 2, 5, 43997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr43997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item534435499504032221 : Extra.Classified 534435499504032221 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [3, 7, 97, 1733, 172049, 879941] ⟨pr3, pr7, pr97, pr1733, pr172049, pr879941, trivial⟩ (by decide +kernel)⟩
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr22171 : Nat.Prime 22171 := 
  lucas 2 [2, 3, 5, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr937 : Nat.Prime 937 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr313 : Nat.Prime 313 := by norm_num
theorem pr1534327 : Nat.Prime 1534327 := 
  lucas 7 [2, 3, 19, 43, 313] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr43, pr313, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5750657597 : Nat.Prime 5750657597 := 
  lucas 2 [2, 2, 937, 1534327] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr937, pr1534327, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr76498697749852201 : Nat.Prime 76498697749852201 := 
  lucas 7 [2, 2, 2, 3, 5, 5, 22171, 5750657597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr5, pr22171, pr5750657597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item535490884248966431 : Extra.Classified 535490884248966431 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [7, 76498697749852201] ⟨pr7, pr76498697749852201, trivial⟩ (by decide +kernel)⟩
theorem pr2083 : Nat.Prime 2083 := by norm_num
theorem pr379 : Nat.Prime 379 := by norm_num
theorem pr18496717 : Nat.Prime 18496717 := 
  lucas 2 [2, 2, 3, 7, 7, 83, 379] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr7, pr7, pr83, pr379, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2663527249 : Nat.Prime 2663527249 := 
  lucas 14 [2, 2, 2, 2, 3, 3, 18496717] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr3, pr18496717, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item535754908829760239 : Extra.Classified 535754908829760239 :=
  Or.inl ⟨14, by decide, by decide, by decide, success [5, 7, 31, 89, 2083, 2663527249] ⟨pr5, pr7, pr31, pr89, pr2083, pr2663527249, trivial⟩ (by decide +kernel)⟩
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr787 : Nat.Prime 787 := by norm_num
theorem pr21529 : Nat.Prime 21529 := 
  lucas 11 [2, 2, 2, 3, 3, 13, 23] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr13, pr23, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr78549245429 : Nat.Prime 78549245429 := 
  lucas 2 [2, 2, 19, 61, 787, 21529] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr19, pr61, pr787, pr21529, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr9088147696135301 : Nat.Prime 9088147696135301 := 
  lucas 3 [2, 2, 5, 5, 13, 89, 78549245429] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr13, pr89, pr78549245429, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item536200714071983783 : Extra.Classified 536200714071983783 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [59, 9088147696135301] ⟨pr59, pr9088147696135301, trivial⟩ (by decide +kernel)⟩
theorem pr2689 : Nat.Prime 2689 := by norm_num
theorem pr1373 : Nat.Prime 1373 := by norm_num
theorem pr733 : Nat.Prime 733 := by norm_num
theorem pr2012819 : Nat.Prime 2012819 := 
  lucas 2 [2, 733, 1373] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr733, pr1373, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15731 : Nat.Prime 15731 := 
  lucas 2 [2, 5, 11, 11, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5699458024021 : Nat.Prime 5699458024021 := 
  lucas 2 [2, 2, 3, 3, 5, 15731, 2012819] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr5, pr15731, pr2012819, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item536404491930736417 : Extra.Classified 536404491930736417 :=
  Or.inl ⟨1, by decide, by decide, by decide, success [5, 7, 2689, 5699458024021] ⟨pr5, pr7, pr2689, pr5699458024021, trivial⟩ (by decide +kernel)⟩
theorem pr701 : Nat.Prime 701 := by norm_num
theorem pr2399 : Nat.Prime 2399 := by norm_num
theorem pr1601 : Nat.Prime 1601 := by norm_num
theorem pr89657 : Nat.Prime 89657 := 
  lucas 3 [2, 2, 2, 7, 1601] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr7, pr1601, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr25462589 : Nat.Prime 25462589 := 
  lucas 2 [2, 2, 71, 89657] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr71, pr89657, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item538038457413711907 : Extra.Classified 538038457413711907 :=
  Or.inl ⟨13, by decide, by decide, by decide, success [5, 7, 359, 701, 2399, 25462589] ⟨pr5, pr7, pr359, pr701, pr2399, pr25462589, trivial⟩ (by decide +kernel)⟩
theorem pr163 : Nat.Prime 163 := by norm_num
theorem pr20747 : Nat.Prime 20747 := 
  lucas 5 [2, 11, 23, 41] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr11, pr23, pr41, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1619 : Nat.Prime 1619 := by norm_num
theorem pr2621 : Nat.Prime 2621 := by norm_num
theorem pr2641133971591 : Nat.Prime 2641133971591 := 
  lucas 3 [2, 3, 5, 1619, 2621, 20747] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1619, pr2621, pr20747, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item539422561223774257 : Extra.Classified 539422561223774257 :=
  Or.inl ⟨3, by decide, by decide, by decide, success [7, 163, 179, 2641133971591] ⟨pr7, pr163, pr179, pr2641133971591, trivial⟩ (by decide +kernel)⟩
theorem pr1087 : Nat.Prime 1087 := by norm_num
theorem pr8929 : Nat.Prime 8929 := by norm_num
theorem pr9199 : Nat.Prime 9199 := by norm_num
theorem pr919901 : Nat.Prime 919901 := 
  lucas 2 [2, 2, 5, 5, 9199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr9199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr524343571 : Nat.Prime 524343571 := 
  lucas 3 [2, 3, 5, 19, 919901] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr19, pr919901, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr55580418527 : Nat.Prime 55580418527 := 
  lucas 5 [2, 53, 524343571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr53, pr524343571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item539453704488982753 : Extra.Classified 539453704488982753 :=
  Or.inl ⟨5, by decide, by decide, by decide, success [1087, 8929, 55580418527] ⟨pr1087, pr8929, pr55580418527, trivial⟩ (by decide +kernel)⟩
theorem pr2089 : Nat.Prime 2089 := by norm_num
theorem pr7243 : Nat.Prime 7243 := by norm_num
theorem pr696008843 : Nat.Prime 696008843 := 
  lucas 2 [2, 23, 2089, 7243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr2089, pr7243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr25690564758289867 : Nat.Prime 25690564758289867 := 
  lucas 3 [2, 3, 19, 47, 83, 83, 696008843] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr47, pr83, pr83, pr696008843, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item539501859924091303 : Extra.Classified 539501859924091303 :=
  Or.inl ⟨12, by decide, by decide, by decide, success [3, 7, 25690564758289867] ⟨pr3, pr7, pr25690564758289867, trivial⟩ (by decide +kernel)⟩
theorem pr3943 : Nat.Prime 3943 := by norm_num
theorem pr1466797 : Nat.Prime 1466797 := 
  lucas 2 [2, 2, 3, 31, 3943] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr31, pr3943, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr757 : Nat.Prime 757 := by norm_num
theorem pr13624182586831 : Nat.Prime 13624182586831 := 
  lucas 11 [2, 3, 5, 409, 757, 1466797] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr409, pr757, pr1466797, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item539667496446964789 : Extra.Classified 539667496446964789 :=
  Or.inl ⟨11, by decide, by decide, by decide, success [11, 13, 277, 13624182586831] ⟨pr11, pr13, pr277, pr13624182586831, trivial⟩ (by decide +kernel)⟩
theorem pr271 : Nat.Prime 271 := by norm_num
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr431 : Nat.Prime 431 := by norm_num
theorem pr439 : Nat.Prime 439 := by norm_num
theorem pr2137946660929 : Nat.Prime 2137946660929 := 
  lucas 11 [2, 2, 2, 2, 2, 2, 3, 3, 3, 13, 431, 439, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr3, pr13, pr431, pr439, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem item540564847589272171 : Extra.Classified 540564847589272171 :=
  Or.inl ⟨10, by decide, by decide, by decide, success [3, 271, 311, 2137946660929] ⟨pr3, pr271, pr311, pr2137946660929, trivial⟩ (by decide +kernel)⟩
def entries : List ℕ := [525630367140969899, 525766379851015123, 526147560941558467, 526651465258785773, 527569470084621973, 527633610459766483, 528152209189400657, 529177704391831223, 529819944140482591, 531181508787384673, 531546999205680371, 531784530455782529, 532674829899801283, 534435499504032221, 535490884248966431, 535754908829760239, 536200714071983783, 536404491930736417, 538038457413711907, 539422561223774257, 539453704488982753, 539501859924091303, 539667496446964789, 540564847589272171]
theorem checked : Safe Extra.Classified entries :=
  cons item525630367140969899 (
  cons item525766379851015123 (
  cons item526147560941558467 (
  cons item526651465258785773 (
  cons item527569470084621973 (
  cons item527633610459766483 (
  cons item528152209189400657 (
  cons item529177704391831223 (
  cons item529819944140482591 (
  cons item531181508787384673 (
  cons item531546999205680371 (
  cons item531784530455782529 (
  cons item532674829899801283 (
  cons item534435499504032221 (
  cons item535490884248966431 (
  cons item535754908829760239 (
  cons item536200714071983783 (
  cons item536404491930736417 (
  cons item538038457413711907 (
  cons item539422561223774257 (
  cons item539453704488982753 (
  cons item539501859924091303 (
  cons item539667496446964789 (
  cons item540564847589272171 (nil))))))))))))))))))))))))
end Sieve.Check15b22
