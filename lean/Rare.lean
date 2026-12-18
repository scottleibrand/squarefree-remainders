import Pratt
namespace Sieve.Rare
open Sieve.Pratt
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
theorem pr7 : Nat.Prime 7 := by norm_num
theorem pr3 : Nat.Prime 3 := by norm_num
theorem pr73 : Nat.Prime 73 := by norm_num
theorem pr19 : Nat.Prime 19 := by norm_num
theorem pr11 : Nat.Prime 11 := by norm_num
theorem pr53 : Nat.Prime 53 := by norm_num
theorem pr41 : Nat.Prime 41 := by norm_num
theorem pr23 : Nat.Prime 23 := by norm_num
theorem pr97 : Nat.Prime 97 := by norm_num
theorem pr5 : Nat.Prime 5 := by norm_num
theorem pr251 : Nat.Prime 251 := by norm_num
theorem pr17 : Nat.Prime 17 := by norm_num
theorem pr13 : Nat.Prime 13 := by norm_num
theorem pr4889 : Nat.Prime 4889 := by norm_num
theorem pr2 : Nat.Prime 2 := by norm_num
theorem pr244451 : Nat.Prime 244451 := 
  lucas 2 [2, 5, 5, 4889] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr5, pr4889, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr617 : Nat.Prime 617 := by norm_num
theorem pr43 : Nat.Prime 43 := by norm_num
theorem pr5624573 : Nat.Prime 5624573 := 
  lucas 2 [2, 2, 43, 53, 617] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr43, pr53, pr617, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr37 : Nat.Prime 37 := by norm_num
theorem pr1248655207 : Nat.Prime 1248655207 := 
  lucas 3 [2, 3, 37, 5624573] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr37, pr5624573, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem positive15 : Squarefree (218243035014578023 - 2^15) :=
  success [5, 11, 13, 244451, 1248655207] ⟨pr5, pr11, pr13, pr244451, pr1248655207, trivial⟩ (by decide +kernel)
theorem positive15Bad (i : ℕ) (lo : 1 ≤ i) (hi : i < 15) : ¬ Squarefree (218243035014578023 - 2^i) := by
  intro h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 73 pr73 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 53 pr53 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 97 pr97 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 251 pr251 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
theorem pr67 : Nat.Prime 67 := by norm_num
theorem pr821 : Nat.Prime 821 := by norm_num
theorem pr7727 : Nat.Prime 7727 := by norm_num
theorem pr2341 : Nat.Prime 2341 := by norm_num
theorem pr2312909 : Nat.Prime 2312909 := 
  lucas 2 [2, 2, 13, 19, 2341] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr13, pr19, pr2341, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem zero : Squarefree (218243035014578023 - 2^0) :=
  success [2, 3, 37, 67, 821, 7727, 2312909] ⟨pr2, pr3, pr37, pr67, pr821, pr7727, pr2312909, trivial⟩ (by decide +kernel)
theorem pr61 : Nat.Prime 61 := by norm_num
theorem pr233 : Nat.Prime 233 := by norm_num
theorem pr29 : Nat.Prime 29 := by norm_num
theorem pr4091 : Nat.Prime 4091 := by norm_num
theorem pr22385953 : Nat.Prime 22385953 := 
  lucas 11 [2, 2, 2, 2, 2, 3, 3, 19, 4091] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr2, pr3, pr3, pr19, pr4091, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr139 : Nat.Prime 139 := by norm_num
theorem pr13901 : Nat.Prime 13901 := 
  lucas 2 [2, 2, 5, 5, 139] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr5, pr5, pr139, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr118108586701384927 : Nat.Prime 118108586701384927 := 
  lucas 5 [2, 3, 17, 61, 61, 13901, 22385953] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr17, pr61, pr61, pr13901, pr22385953, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem primeAt118108586701384927 : Nat.Prime 118108586701384927 ∧ 118108586701384927 % 36 = 7 := ⟨pr118108586701384927, by decide⟩
theorem pr10321 : Nat.Prime 10321 := 
  lucas 7 [2, 2, 2, 2, 3, 5, 43] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr2, pr2, pr3, pr5, pr43, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr89 : Nat.Prime 89 := by norm_num
theorem pr311 : Nat.Prime 311 := by norm_num
theorem pr1142699837 : Nat.Prime 1142699837 := 
  lucas 2 [2, 2, 89, 311, 10321] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr89, pr311, pr10321, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr130267781419 : Nat.Prime 130267781419 := 
  lucas 2 [2, 3, 19, 1142699837] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr19, pr1142699837, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr3908033442571 : Nat.Prime 3908033442571 := 
  lucas 10 [2, 3, 5, 130267781419] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr130267781419, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr1711718647846099 : Nat.Prime 1711718647846099 := 
  lucas 2 [2, 3, 73, 3908033442571] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr73, pr3908033442571, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem prime12 : Squarefree (118108586701384927 - 2^12) :=
  success [3, 23, 1711718647846099] ⟨pr3, pr23, pr1711718647846099, trivial⟩ (by decide +kernel)
theorem prime12Bad (i : ℕ) (lo : 0 ≤ i) (hi : i < 12) : ¬ Squarefree (118108586701384927 - 2^i) := by
  intro h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 61 pr61 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 233 pr233 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 41 pr41 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
theorem pr31 : Nat.Prime 31 := by norm_num
theorem pr47 : Nat.Prime 47 := by norm_num
theorem pr167 : Nat.Prime 167 := by norm_num
theorem pr7583 : Nat.Prime 7583 := by norm_num
theorem pr189954151 : Nat.Prime 189954151 := 
  lucas 6 [2, 3, 5, 5, 167, 7583] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr3, pr5, pr5, pr167, pr7583, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem primeAt189954151 : Nat.Prime 189954151 ∧ 189954151 % 36 = 7 := ⟨pr189954151, by decide⟩
theorem pr463 : Nat.Prime 463 := by norm_num
theorem pr179 : Nat.Prime 179 := by norm_num
theorem pr191 : Nat.Prime 191 := by norm_num
theorem pr63318029 : Nat.Prime 63318029 := 
  lucas 2 [2, 2, 179, 191, 463] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr179, pr191, pr463, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem first6 : Squarefree (189954151 - 2^6) :=
  success [3, 63318029] ⟨pr3, pr63318029, trivial⟩ (by decide +kernel)
theorem first6Bad (i : ℕ) (lo : 0 ≤ i) (hi : i < 6) : ¬ Squarefree (189954151 - 2^i) := by
  intro h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
theorem pr887 : Nat.Prime 887 := by norm_num
theorem pr1579 : Nat.Prime 1579 := by norm_num
theorem pr423173 : Nat.Prime 423173 := 
  lucas 2 [2, 2, 67, 1579] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr67, pr1579, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr5078077 : Nat.Prime 5078077 := 
  lucas 2 [2, 2, 3, 423173] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr2, pr3, pr423173, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem pr6689 : Nat.Prime 6689 := by norm_num
theorem pr601 : Nat.Prime 601 := by norm_num
theorem pr1165825811 : Nat.Prime 1165825811 := 
  lucas 2 [2, 5, 29, 601, 6689] (by decide +kernel) (by decide +kernel)
    ⟨pr2, pr5, pr29, pr601, pr6689, trivial⟩ (by decide +kernel) (by decide +kernel)
theorem odd16 : Squarefree (2196376850869726373 - 2^16) :=
  success [7, 53, 5078077, 1165825811] ⟨pr7, pr53, pr5078077, pr1165825811, trivial⟩ (by decide +kernel)
theorem odd16Bad (i : ℕ) (lo : 0 ≤ i) (hi : i < 16) : ¬ Squarefree (2196376850869726373 - 2^i) := by
  intro h
  have hs := Nat.squarefree_iff_prime_squarefree.mp h
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hs 2 pr2 (by decide +kernel)
  · exact hs 11 pr11 (by decide +kernel)
  · exact hs 13 pr13 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 7 pr7 (by decide +kernel)
  · exact hs 19 pr19 (by decide +kernel)
  · exact hs 47 pr47 (by decide +kernel)
  · exact hs 17 pr17 (by decide +kernel)
  · exact hs 887 pr887 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
  · exact hs 37 pr37 (by decide +kernel)
  · exact hs 5 pr5 (by decide +kernel)
  · exact hs 29 pr29 (by decide +kernel)
  · exact hs 23 pr23 (by decide +kernel)
  · exact hs 31 pr31 (by decide +kernel)
  · exact hs 3 pr3 (by decide +kernel)
end Sieve.Rare
