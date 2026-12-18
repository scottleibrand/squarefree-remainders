import Pratt
namespace Sieve.Construct
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr859 : Nat.Prime 859 := by norm_num
theorem pr1283 : Nat.Prime 1283 := by norm_num
theorem pr349 : Nat.Prime 349 := by norm_num
theorem pr2686603 : Nat.Prime 2686603 := 
  lucas 3 [2, 3, 349, 1283] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr349, pr1283, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5501 : Nat.Prime 5501 := by norm_num
theorem pr422088328621681 : Nat.Prime 422088328621681 := 
  lucas 11 [2, 2, 2, 2, 3, 5, 7, 17, 5501, 2686603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr7, pr17, pr5501, pr2686603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first14at2538017120002184237 : 2538017120002184237%2 = 1 ∧ 2^14 < 2538017120002184237 ∧ Squarefree (2538017120002184237 - 2^14) ∧
    (∀ i : ℕ, i < 14 → ¬ Squarefree (2538017120002184237 - 2^i)) := by
  refine ⟨by decide,by decide,success [7, 859, 422088328621681] ⟨pr7, pr859, pr422088328621681, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
#print axioms first14at2538017120002184237
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr269 : Nat.Prime 269 := by norm_num
theorem pr9973 : Nat.Prime 9973 := by norm_num
theorem pr1447 : Nat.Prime 1447 := by norm_num
theorem pr43411 : Nat.Prime 43411 := 
  lucas 3 [2, 3, 5, 1447] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr1447, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr367 : Nat.Prime 367 := by norm_num
theorem pr256901 : Nat.Prime 256901 := 
  lucas 10 [2, 2, 5, 5, 7, 367] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr7, pr367, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first15at1360675580689536562921 : 1360675580689536562921%2 = 1 ∧ 2^15 < 1360675580689536562921 ∧ Squarefree (1360675580689536562921 - 2^15) ∧
    (∀ i : ℕ, i < 15 → ¬ Squarefree (1360675580689536562921 - 2^i)) := by
  refine ⟨by decide,by decide,success [7, 73, 89, 269, 9973, 43411, 256901] ⟨pr7, pr73, pr89, pr269, pr9973, pr43411, pr256901, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
#print axioms first15at1360675580689536562921
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr643 : Nat.Prime 643 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr2797 : Nat.Prime 2797 := by norm_num
theorem pr2927 : Nat.Prime 2927 := by norm_num
theorem pr461 : Nat.Prime 461 := by norm_num
theorem pr11987 : Nat.Prime 11987 := 
  lucas 2 [2, 13, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr739 : Nat.Prime 739 := by norm_num
theorem pr17737 : Nat.Prime 17737 := 
  lucas 7 [2, 2, 2, 3, 739] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr739, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr241027 : Nat.Prime 241027 := 
  lucas 2 [2, 3, 17, 17, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at9649379596376963858053 : 9649379596376963858053%2 = 1 ∧ 2^17 < 9649379596376963858053 ∧ Squarefree (9649379596376963858053 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (9649379596376963858053 - 2^i)) := by
  refine ⟨by decide,by decide,success [23, 2797, 2927, 11987, 17737, 241027] ⟨pr23, pr2797, pr2927, pr11987, pr17737, pr241027, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 643 pr643 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
#print axioms first17at9649379596376963858053
theorem pr281 : Nat.Prime 281 := by norm_num
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr71 : Nat.Prime 71 := by norm_num
theorem pr6480739 : Nat.Prime 6480739 := 
  lucas 2 [2, 3, 3, 11, 71, 461] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr11, pr71, pr461, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2707 : Nat.Prime 2707 := by norm_num
theorem pr10080869 : Nat.Prime 10080869 := 
  lucas 3 [2, 2, 7, 7, 19, 2707] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr19, pr2707, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr569 : Nat.Prime 569 := by norm_num
theorem pr541 : Nat.Prime 541 := by norm_num
theorem pr19477 : Nat.Prime 19477 := 
  lucas 6 [2, 2, 3, 3, 541] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr541, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr132988957 : Nat.Prime 132988957 := 
  lucas 2 [2, 2, 3, 569, 19477] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr569, pr19477, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at26065096505364063025433 : 26065096505364063025433%2 = 1 ∧ 2^17 < 26065096505364063025433 ∧ Squarefree (26065096505364063025433 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (26065096505364063025433 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 6480739, 10080869, 132988957] ⟨pr3, pr6480739, pr10080869, pr132988957, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 281 pr281 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 103 pr103 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
#print axioms first17at26065096505364063025433
theorem pr331 : Nat.Prime 331 := by norm_num
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr173 : Nat.Prime 173 := by norm_num
theorem pr673 : Nat.Prime 673 := by norm_num
theorem pr500713 : Nat.Prime 500713 := 
  lucas 7 [2, 2, 2, 3, 31, 673] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr31, pr673, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3004279 : Nat.Prime 3004279 := 
  lucas 3 [2, 3, 500713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr500713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3118441603 : Nat.Prime 3118441603 := 
  lucas 2 [2, 3, 173, 3004279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr173, pr3004279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1511 : Nat.Prime 1511 := by norm_num
theorem pr6841 : Nat.Prime 6841 := by norm_num
theorem pr1418320391763081533 : Nat.Prime 1418320391763081533 := 
  lucas 2 [2, 2, 11, 1511, 6841, 3118441603] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr1511, pr6841, pr3118441603, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr147505320743360479433 : Nat.Prime 147505320743360479433 := 
  lucas 3 [2, 2, 2, 13, 1418320391763081533] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr13, pr1418320391763081533, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at40268952562937411016281 : 40268952562937411016281%2 = 1 ∧ 2^17 < 40268952562937411016281 ∧ Squarefree (40268952562937411016281 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (40268952562937411016281 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 7, 13, 147505320743360479433] ⟨pr3, pr7, pr13, pr147505320743360479433, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 73 pr73 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 331 pr331 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
#print axioms first17at40268952562937411016281
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr1597 : Nat.Prime 1597 := by norm_num
theorem pr744203 : Nat.Prime 744203 := 
  lucas 2 [2, 233, 1597] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr233, pr1597, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr79 : Nat.Prime 79 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr16879 : Nat.Prime 16879 := 
  lucas 3 [2, 3, 29, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr150708168703 : Nat.Prime 150708168703 := 
  lucas 3 [2, 3, 3, 3, 7, 13, 23, 79, 16879] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr13, pr23, pr79, pr16879, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3321207039344329130909 : Nat.Prime 3321207039344329130909 := 
  lucas 2 [2, 2, 11, 673, 744203, 150708168703] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr11, pr673, pr744203, pr150708168703, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at69745347826230911880161 : 69745347826230911880161%2 = 1 ∧ 2^17 < 69745347826230911880161 ∧ Squarefree (69745347826230911880161 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (69745347826230911880161 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 7, 3321207039344329130909] ⟨pr3, pr7, pr3321207039344329130909, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
#print axioms first17at69745347826230911880161
theorem pr113 : Nat.Prime 113 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr59 : Nat.Prime 59 := by norm_num
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr4327 : Nat.Prime 4327 := by norm_num
theorem pr2591 : Nat.Prime 2591 := by norm_num
theorem pr46639 : Nat.Prime 46639 := 
  lucas 6 [2, 3, 3, 2591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr2591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1078480237 : Nat.Prime 1078480237 := 
  lucas 19 [2, 2, 3, 41, 47, 46639] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr41, pr47, pr46639, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr433 : Nat.Prime 433 := by norm_num
theorem pr563180222800927 : Nat.Prime 563180222800927 := 
  lucas 5 [2, 3, 3, 67, 433, 1078480237] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr67, pr433, pr1078480237, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at78645454834875830097289 : 78645454834875830097289%2 = 1 ∧ 2^17 < 78645454834875830097289 ∧ Squarefree (78645454834875830097289 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (78645454834875830097289 - 2^i)) := by
  refine ⟨by decide,by decide,success [59, 547, 4327, 563180222800927] ⟨pr59, pr547, pr4327, pr563180222800927, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 97 pr97 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 113 pr113 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 67 pr67 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
#print axioms first17at78645454834875830097289
theorem pr2617 : Nat.Prime 2617 := by norm_num
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr560039 : Nat.Prime 560039 := 
  lucas 7 [2, 107, 2617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr107, pr2617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr514867 : Nat.Prime 514867 := 
  lucas 2 [2, 3, 11, 29, 269] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr29, pr269, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2059469 : Nat.Prime 2059469 := 
  lucas 2 [2, 2, 514867] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr514867, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14869 : Nat.Prime 14869 := 
  lucas 2 [2, 2, 3, 3, 7, 59] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7, pr59, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr709 : Nat.Prime 709 := by norm_num
theorem pr63252727 : Nat.Prime 63252727 := 
  lucas 3 [2, 3, 709, 14869] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr709, pr14869, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3355912402722343881623 : Nat.Prime 3355912402722343881623 := 
  lucas 5 [2, 23, 560039, 2059469, 63252727] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr23, pr560039, pr2059469, pr63252727, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first17at52080404577848054699038409 : 52080404577848054699038409%2 = 1 ∧ 2^17 < 52080404577848054699038409 ∧ Squarefree (52080404577848054699038409 - 2^17) ∧
    (∀ i : ℕ, i < 17 → ¬ Squarefree (52080404577848054699038409 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 7, 739, 3355912402722343881623] ⟨pr3, pr7, pr739, pr3355912402722343881623, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
#print axioms first17at52080404577848054699038409
theorem pr109625569 : Nat.Prime 109625569 := 
  lucas 19 [2, 2, 2, 2, 2, 3, 13, 13, 29, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr13, pr13, pr29, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr69064108471 : Nat.Prime 69064108471 := 
  lucas 12 [2, 3, 3, 5, 7, 109625569] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr5, pr7, pr109625569, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr187181 : Nat.Prime 187181 := 
  lucas 3 [2, 2, 5, 7, 7, 191] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr7, pr7, pr191, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5989793 : Nat.Prime 5989793 := 
  lucas 3 [2, 2, 2, 2, 2, 187181] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr187181, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr247773777239 : Nat.Prime 247773777239 := 
  lucas 7 [2, 13, 37, 43, 5989793] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr37, pr43, pr5989793, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr7930923433346968741514135017 : Nat.Prime 7930923433346968741514135017 := 
  lucas 7 [2, 2, 2, 3, 3, 41, 157, 69064108471, 247773777239] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr41, pr157, pr69064108471, pr247773777239, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first18at7930923433346968741514397161 : 7930923433346968741514397161%2 = 1 ∧ 2^18 < 7930923433346968741514397161 ∧ Squarefree (7930923433346968741514397161 - 2^18) ∧
    (∀ i : ℕ, i < 18 → ¬ Squarefree (7930923433346968741514397161 - 2^i)) := by
  refine ⟨by decide,by decide,success [7930923433346968741514135017] ⟨pr7930923433346968741514135017, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
#print axioms first18at7930923433346968741514397161
theorem pr761 : Nat.Prime 761 := by norm_num
theorem pr408217 : Nat.Prime 408217 := 
  lucas 5 [2, 2, 2, 3, 73, 233] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr73, pr233, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2449303 : Nat.Prime 2449303 := 
  lucas 3 [2, 3, 408217] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr408217, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1187 : Nat.Prime 1187 := by norm_num
theorem pr2857 : Nat.Prime 2857 := by norm_num
theorem pr2014407847 : Nat.Prime 2014407847 := 
  lucas 3 [2, 3, 3, 3, 11, 1187, 2857] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr11, pr1187, pr2857, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr15313 : Nat.Prime 15313 := 
  lucas 5 [2, 2, 2, 2, 3, 11, 29] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr11, pr29, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr151 : Nat.Prime 151 := by norm_num
theorem pr18631362926111044001 : Nat.Prime 18631362926111044001 := 
  lucas 3 [2, 2, 2, 2, 2, 5, 5, 5, 151, 15313, 2014407847] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr5, pr5, pr151, pr15313, pr2014407847, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first20at1076548228694715265327196767649 : 1076548228694715265327196767649%2 = 1 ∧ 2^20 < 1076548228694715265327196767649 ∧ Squarefree (1076548228694715265327196767649 - 2^20) ∧
    (∀ i : ℕ, i < 20 → ¬ Squarefree (1076548228694715265327196767649 - 2^i)) := by
  refine ⟨by decide,by decide,success [31, 761, 2449303, 18631362926111044001] ⟨pr31, pr761, pr2449303, pr18631362926111044001, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 59 pr59 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
#print axioms first20at1076548228694715265327196767649
theorem pr317 : Nat.Prime 317 := by norm_num
theorem pr570601 : Nat.Prime 570601 := 
  lucas 14 [2, 2, 2, 3, 3, 5, 5, 317] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr5, pr5, pr317, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr571381 : Nat.Prime 571381 := 
  lucas 2 [2, 2, 3, 5, 89, 107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr89, pr107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4813 : Nat.Prime 4813 := by norm_num
theorem pr28879 : Nat.Prime 28879 := 
  lucas 3 [2, 3, 4813] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr4813, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1013 : Nat.Prime 1013 := by norm_num
theorem pr5749 : Nat.Prime 5749 := by norm_num
theorem pr7103 : Nat.Prime 7103 := by norm_num
theorem pr255709 : Nat.Prime 255709 := 
  lucas 6 [2, 2, 3, 3, 7103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr3, pr7103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr17362847082106884731111 : Nat.Prime 17362847082106884731111 := 
  lucas 7 [2, 5, 47, 859, 1013, 5749, 28879, 255709] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr47, pr859, pr1013, pr5749, pr28879, pr255709, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first22at16982456792016751005745155764330977 : 16982456792016751005745155764330977%2 = 1 ∧ 2^22 < 16982456792016751005745155764330977 ∧ Squarefree (16982456792016751005745155764330977 - 2^22) ∧
    (∀ i : ℕ, i < 22 → ¬ Squarefree (16982456792016751005745155764330977 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 570601, 571381, 17362847082106884731111] ⟨pr3, pr570601, pr571381, pr17362847082106884731111, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 59 pr59 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
#print axioms first22at16982456792016751005745155764330977
theorem pr18539 : Nat.Prime 18539 := 
  lucas 6 [2, 13, 23, 31] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr13, pr23, pr31, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1783 : Nat.Prime 1783 := by norm_num
theorem pr21397 : Nat.Prime 21397 := 
  lucas 2 [2, 2, 3, 1783] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr1783, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1103 : Nat.Prime 1103 := by norm_num
theorem pr46327 : Nat.Prime 46327 := 
  lucas 3 [2, 3, 7, 1103] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr1103, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr98809 : Nat.Prime 98809 := 
  lucas 17 [2, 2, 2, 3, 23, 179] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr23, pr179, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr101921 : Nat.Prime 101921 := 
  lucas 11 [2, 2, 2, 2, 2, 5, 7, 7, 13] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr5, pr7, pr7, pr13, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1549 : Nat.Prime 1549 := by norm_num
theorem pr179978217061 : Nat.Prime 179978217061 := 
  lucas 2 [2, 2, 3, 5, 19, 1549, 101921] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr19, pr1549, pr101921, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr213401611794964189 : Nat.Prime 213401611794964189 := 
  lucas 2 [2, 2, 3, 98809, 179978217061] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr98809, pr179978217061, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr501865923424059032961775493 : Nat.Prime 501865923424059032961775493 := 
  lucas 2 [2, 2, 7, 7, 7, 37, 46327, 213401611794964189] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr7, pr7, pr7, pr37, pr46327, pr213401611794964189, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr796318656424846459708962321750254477 : Nat.Prime 796318656424846459708962321750254477 := 
  lucas 2 [2, 2, 18539, 21397, 501865923424059032961775493] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr18539, pr21397, pr501865923424059032961775493, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first24at74057635047510720752933495922790443577 : 74057635047510720752933495922790443577%2 = 1 ∧ 2^24 < 74057635047510720752933495922790443577 ∧ Squarefree (74057635047510720752933495922790443577 - 2^24) ∧
    (∀ i : ℕ, i < 24 → ¬ Squarefree (74057635047510720752933495922790443577 - 2^i)) := by
  refine ⟨by decide,by decide,success [3, 31, 796318656424846459708962321750254477] ⟨pr3, pr31, pr796318656424846459708962321750254477, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 59 pr59 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 67 pr67 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
#print axioms first24at74057635047510720752933495922790443577
theorem pr503 : Nat.Prime 503 := by norm_num
theorem pr33199 : Nat.Prime 33199 := 
  lucas 3 [2, 3, 11, 503] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr503, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2390329 : Nat.Prime 2390329 := 
  lucas 11 [2, 2, 2, 3, 3, 33199] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr3, pr33199, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr286839481 : Nat.Prime 286839481 := 
  lucas 7 [2, 2, 2, 3, 5, 2390329] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr3, pr5, pr2390329, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr83227 : Nat.Prime 83227 := 
  lucas 5 [2, 3, 11, 13, 97] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr11, pr13, pr97, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr499363 : Nat.Prime 499363 := 
  lucas 3 [2, 3, 83227] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr83227, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr14980891 : Nat.Prime 14980891 := 
  lucas 7 [2, 3, 5, 499363] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr499363, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2593 : Nat.Prime 2593 := by norm_num
theorem pr15559 : Nat.Prime 15559 := 
  lucas 3 [2, 3, 2593] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr2593, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr4195578295243 : Nat.Prime 4195578295243 := 
  lucas 5 [2, 3, 3, 15559, 14980891] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr15559, pr14980891, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2333 : Nat.Prime 2333 := by norm_num
theorem pr139981 : Nat.Prime 139981 := 
  lucas 10 [2, 2, 3, 5, 2333] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr5, pr2333, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr607 : Nat.Prime 607 := by norm_num
theorem pr102096187 : Nat.Prime 102096187 := 
  lucas 2 [2, 3, 17, 17, 97, 607] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr17, pr97, pr607, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr84545317056010191880528565611 : Nat.Prime 84545317056010191880528565611 := 
  lucas 2 [2, 3, 5, 47, 139981, 102096187, 4195578295243] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr47, pr139981, pr102096187, pr4195578295243, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first25at2303838812206009080123516637725733904077 : 2303838812206009080123516637725733904077%2 = 1 ∧ 2^25 < 2303838812206009080123516637725733904077 ∧ Squarefree (2303838812206009080123516637725733904077 - 2^25) ∧
    (∀ i : ℕ, i < 25 → ¬ Squarefree (2303838812206009080123516637725733904077 - 2^i)) := by
  refine ⟨by decide,by decide,success [5, 19, 286839481, 84545317056010191880528565611] ⟨pr5, pr19, pr286839481, pr84545317056010191880528565611, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 71 pr71 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 67 pr67 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 59 pr59 (by decide +kernel)
#print axioms first25at2303838812206009080123516637725733904077
theorem pr199 : Nat.Prime 199 := by norm_num
theorem pr17435983 : Nat.Prime 17435983 := 
  lucas 5 [2, 3, 17, 199, 859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr199, pr859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr30413620018867 : Nat.Prime 30413620018867 := 
  lucas 2 [2, 3, 7, 7, 17, 349, 17435983] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr7, pr17, pr349, pr17435983, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr28183 : Nat.Prime 28183 := 
  lucas 3 [2, 3, 7, 11, 61] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr7, pr11, pr61, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr1381 : Nat.Prime 1381 := by norm_num
theorem pr24859 : Nat.Prime 24859 := 
  lucas 2 [2, 3, 3, 1381] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr1381, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr772347602107 : Nat.Prime 772347602107 := 
  lucas 3 [2, 3, 3, 43, 137, 293, 24859] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr43, pr137, pr293, pr24859, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr134388482766619 : Nat.Prime 134388482766619 := 
  lucas 2 [2, 3, 29, 772347602107] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr29, pr772347602107, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr2171344543435391030089051795520947151 : Nat.Prime 2171344543435391030089051795520947151 := 
  lucas 7 [2, 5, 5, 13, 29, 28183, 30413620018867, 134388482766619] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr13, pr29, pr28183, pr30413620018867, pr134388482766619, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first26at21311746693818362960324043373038163395929 : 21311746693818362960324043373038163395929%2 = 1 ∧ 2^26 < 21311746693818362960324043373038163395929 ∧ Squarefree (21311746693818362960324043373038163395929 - 2^26) ∧
    (∀ i : ℕ, i < 26 → ¬ Squarefree (21311746693818362960324043373038163395929 - 2^i)) := by
  refine ⟨by decide,by decide,success [5, 13, 151, 2171344543435391030089051795520947151] ⟨pr5, pr13, pr151, pr2171344543435391030089051795520947151, trivial⟩ (by decide +kernel),?_⟩
  intro i hi h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 43 pr43 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 59 pr59 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 71 pr71 (by decide +kernel)
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 67 pr67 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
#print axioms first26at21311746693818362960324043373038163395929
end Sieve.Construct
