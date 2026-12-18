import Basic
namespace Sieve.Extra
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
def special : List ℕ := [283730850597604673, 934335152568617017, 1365552753322785133, 1412264728428917323, 1650637830497521457, 1968863020431454417]
def Classified (n : ℕ) := Certify.Good 14 n ∨ (Certify.Good 15 n ∧ n ∈ special)
theorem clear {n : ℕ} (c : Classified n) : Certify.Good 15 n := by
  rcases c with ⟨i,h,g,d,t⟩|h
  · exact ⟨i,h,by omega,d,t⟩
  · exact h.1
theorem comp {n : ℕ} (d : ℕ) (h : 1 < d ∧ d < n ∧ d ∣ n) : ¬ Nat.Prime n := by
  intro hp
  have v := (Nat.dvd_prime hp).mp h.2.2
  omega

theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr157 : Nat.Prime 157 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr7 : Nat.Prime 7 := by norm_num
theorem bad283730850597604673 : ¬ Certify.Good 14 283730850597604673 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 29 pr29 (by decide +kernel)
  · exact hh 73 pr73 (by decide +kernel)
  · exact hh 43 pr43 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 157 pr157 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 23 pr23 (by decide +kernel)
  · exact hh 47 pr47 (by decide +kernel)
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 31 pr31 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
theorem composite283730850597604673 : ¬ Nat.Prime 283730850597604673 := comp 37 (by decide +kernel)
theorem pr2 : Nat.Prime 2 := by norm_num
theorem nozero283730850597604673 : ¬ Squarefree (283730850597604673 - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h 2 pr2 (by decide +kernel)
theorem pr107 : Nat.Prime 107 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr67 : Nat.Prime 67 := by norm_num
theorem bad934335152568617017 : ¬ Certify.Good 14 934335152568617017 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
  · exact hh 107 pr107 (by decide +kernel)
  · exact hh 17 pr17 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 23 pr23 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 179 pr179 (by decide +kernel)
  · exact hh 13 pr13 (by decide +kernel)
  · exact hh 43 pr43 (by decide +kernel)
  · exact hh 67 pr67 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
theorem composite934335152568617017 : ¬ Nat.Prime 934335152568617017 := comp 643 (by decide +kernel)
theorem nozero934335152568617017 : ¬ Squarefree (934335152568617017 - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h 2 pr2 (by decide +kernel)
theorem pr547 : Nat.Prime 547 := by norm_num
theorem pr83 : Nat.Prime 83 := by norm_num
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr89 : Nat.Prime 89 := by norm_num
theorem bad1365552753322785133 : ¬ Certify.Good 14 1365552753322785133 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 13 pr13 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 547 pr547 (by decide +kernel)
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 29 pr29 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 83 pr83 (by decide +kernel)
  · exact hh 37 pr37 (by decide +kernel)
  · exact hh 17 pr17 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
  · exact hh 89 pr89 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
theorem composite1365552753322785133 : ¬ Nat.Prime 1365552753322785133 := comp 127 (by decide +kernel)
theorem nozero1365552753322785133 : ¬ Squarefree (1365552753322785133 - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h 2 pr2 (by decide +kernel)
theorem pr103 : Nat.Prime 103 := by norm_num
theorem pr79 : Nat.Prime 79 := by norm_num
theorem bad1412264728428917323 : ¬ Certify.Good 14 1412264728428917323 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 37 pr37 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 29 pr29 (by decide +kernel)
  · exact hh 103 pr103 (by decide +kernel)
  · exact hh 13 pr13 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 17 pr17 (by decide +kernel)
  · exact hh 31 pr31 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 79 pr79 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
theorem pr997 : Nat.Prime 997 := by norm_num
theorem pr95713 : Nat.Prime 95713 := 
  lucas 5 [2, 2, 2, 2, 2, 3, 997] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr997, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr574279 : Nat.Prime 574279 := 
  lucas 3 [2, 3, 95713] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr95713, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr694877591 : Nat.Prime 694877591 := 
  lucas 11 [2, 5, 11, 11, 574279] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr11, pr11, pr574279, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr137 : Nat.Prime 137 := by norm_num
theorem pr211 : Nat.Prime 211 := by norm_num
theorem pr10926847 : Nat.Prime 10926847 := 
  lucas 3 [2, 3, 3, 3, 7, 137, 211] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr3, pr3, pr7, pr137, pr211, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1412264728428917323 : Nat.Prime 1412264728428917323 := 
  lucas 2 [2, 3, 31, 10926847, 694877591] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr31, pr10926847, pr694877591, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem zero1412264728428917323 : Squarefree (1412264728428917323 - 2^0) := success [2, 3, 31, 10926847, 694877591] ⟨pr2, pr3, pr31, pr10926847, pr694877591, trivial⟩ (by decide +kernel)
theorem pr293 : Nat.Prime 293 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr149 : Nat.Prime 149 := by norm_num
theorem pr101 : Nat.Prime 101 := by norm_num
theorem bad1650637830497521457 : ¬ Certify.Good 14 1650637830497521457 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 293 pr293 (by decide +kernel)
  · exact hh 89 pr89 (by decide +kernel)
  · exact hh 53 pr53 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 29 pr29 (by decide +kernel)
  · exact hh 149 pr149 (by decide +kernel)
  · exact hh 101 pr101 (by decide +kernel)
  · exact hh 31 pr31 (by decide +kernel)
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
theorem composite1650637830497521457 : ¬ Nat.Prime 1650637830497521457 := comp 59 (by decide +kernel)
theorem nozero1650637830497521457 : ¬ Squarefree (1650637830497521457 - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h 2 pr2 (by decide +kernel)
theorem pr349 : Nat.Prime 349 := by norm_num
theorem bad1968863020431454417 : ¬ Certify.Good 14 1968863020431454417 := by
  rintro ⟨i,hi,hj,_,hs⟩
  have hh := Nat.squarefree_iff_prime_squarefree.mp hs
  have h : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh 349 pr349 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 83 pr83 (by decide +kernel)
  · exact hh 23 pr23 (by decide +kernel)
  · exact hh 7 pr7 (by decide +kernel)
  · exact hh 79 pr79 (by decide +kernel)
  · exact hh 19 pr19 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
  · exact hh 11 pr11 (by decide +kernel)
  · exact hh 13 pr13 (by decide +kernel)
  · exact hh 47 pr47 (by decide +kernel)
  · exact hh 17 pr17 (by decide +kernel)
  · exact hh 5 pr5 (by decide +kernel)
  · exact hh 3 pr3 (by decide +kernel)
theorem composite1968863020431454417 : ¬ Nat.Prime 1968863020431454417 := comp 283 (by decide +kernel)
theorem nozero1968863020431454417 : ¬ Squarefree (1968863020431454417 - 2^0) := fun h => Nat.squarefree_iff_prime_squarefree.mp h 2 pr2 (by decide +kernel)
theorem allBad : Safe (fun n => ¬ Certify.Good 14 n) special := cons bad283730850597604673 (cons bad934335152568617017 (cons bad1365552753322785133 (cons bad1412264728428917323 (cons bad1650637830497521457 (cons bad1968863020431454417 (nil))))))
end Sieve.Extra
