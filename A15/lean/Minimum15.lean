import Next
import Check15b0
import Check15b1
import Check15b2
import Check15b3
import Check15b4
import Check15b5
import Check15b6
import Check15b7
import Check15b8
import Check15b9
import Check15b10
import Check15b11
import Check15b12
import Check15b13
import Check15b14
import Check15b15
import Check15b16
import Check15b17
import Check15b18
import Check15b19
import Check15b20
import Check15b21
import Check15b22
import Check15b23
import Check15b24
import Check15b25
import Check15b26
import Check15b27
import Check15b28
import Check15b29
import Check15b30
import Check15b31
import Check15b32
import Check15b33
import Check15b34
import Check15b35
import Check15b36
import Check15b37
import Check15b38
import Check15b39
import Check15b40
import Check15b41
import Check15b42
import Check15b43
import Check15b44
import Check15b45
import Check15b46
import Check15b47
import Check15b48
import Check15b49
import Check15b50
import Check15b51
import Check15b52
import Check15b53
import Check15b54
import Check15b55
import Check15b56
import Check15b57
import Check15b58
import Check15b59
import Check15b60
import Check15b61
import Check15b62
import Check15b63
import Check15b64
import Check15b65
import Check15b66
import Check15b67
import Check15b68
import Check15b69
import Check15b70
import Check15b71
import Check15b72
import Check15b73
import Check15b74
import Check15b75
import Check15b76
import Check15b77
import Check15b78
import Check15b79
import Check15b80
import Check15b81
import Check15b82
import Check15b83
import Check15b84
import Check15b85
import Check15b86
import Check15b87
import Check15b88
import Check15b89
import Check15b90
import Check15b91
import Check15b92
import Check15b93
import Check15b94
import Check15b95
import Check15b96
import Check15b97
import Check15b98
import Check15b99
import Check15b100
import Check15b101
import Check15b102
import Check15b103
import Check15b104
import Check15b105
import Check15b106
import Check15b107
import Check15b108
import Check15b109
import Check15b110
import Check15b111
import Check15b112
import Check15b113
import Check15b114
import Check15b115
import Check15b116
import Check15b117
import Check15b118
import Check15b119
import Check15b120
import Check15b121
import Check15b122
import Check15b123
import Check15b124
import Check15b125
import Check15b126
import Check15b127
import Check15b128
import Check15b129
import Check15b130
import Check15b131
import Check15b132
import Check15b133
import Check15b134
namespace Sieve.Finish
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
abbrev upper15 : ℕ := 2196376850869726373
def cleared15 : List ℕ := Check15b0.entries ++ Check15b1.entries ++ Check15b2.entries ++ Check15b3.entries ++ Check15b4.entries ++ Check15b5.entries ++ Check15b6.entries ++ Check15b7.entries ++ Check15b8.entries ++ Check15b9.entries ++ Check15b10.entries ++ Check15b11.entries ++ Check15b12.entries ++ Check15b13.entries ++ Check15b14.entries ++ Check15b15.entries ++ Check15b16.entries ++ Check15b17.entries ++ Check15b18.entries ++ Check15b19.entries ++ Check15b20.entries ++ Check15b21.entries ++ Check15b22.entries ++ Check15b23.entries ++ Check15b24.entries ++ Check15b25.entries ++ Check15b26.entries ++ Check15b27.entries ++ Check15b28.entries ++ Check15b29.entries ++ Check15b30.entries ++ Check15b31.entries ++ Check15b32.entries ++ Check15b33.entries ++ Check15b34.entries ++ Check15b35.entries ++ Check15b36.entries ++ Check15b37.entries ++ Check15b38.entries ++ Check15b39.entries ++ Check15b40.entries ++ Check15b41.entries ++ Check15b42.entries ++ Check15b43.entries ++ Check15b44.entries ++ Check15b45.entries ++ Check15b46.entries ++ Check15b47.entries ++ Check15b48.entries ++ Check15b49.entries ++ Check15b50.entries ++ Check15b51.entries ++ Check15b52.entries ++ Check15b53.entries ++ Check15b54.entries ++ Check15b55.entries ++ Check15b56.entries ++ Check15b57.entries ++ Check15b58.entries ++ Check15b59.entries ++ Check15b60.entries ++ Check15b61.entries ++ Check15b62.entries ++ Check15b63.entries ++ Check15b64.entries ++ Check15b65.entries ++ Check15b66.entries ++ Check15b67.entries ++ Check15b68.entries ++ Check15b69.entries ++ Check15b70.entries ++ Check15b71.entries ++ Check15b72.entries ++ Check15b73.entries ++ Check15b74.entries ++ Check15b75.entries ++ Check15b76.entries ++ Check15b77.entries ++ Check15b78.entries ++ Check15b79.entries ++ Check15b80.entries ++ Check15b81.entries ++ Check15b82.entries ++ Check15b83.entries ++ Check15b84.entries ++ Check15b85.entries ++ Check15b86.entries ++ Check15b87.entries ++ Check15b88.entries ++ Check15b89.entries ++ Check15b90.entries ++ Check15b91.entries ++ Check15b92.entries ++ Check15b93.entries ++ Check15b94.entries ++ Check15b95.entries ++ Check15b96.entries ++ Check15b97.entries ++ Check15b98.entries ++ Check15b99.entries ++ Check15b100.entries ++ Check15b101.entries ++ Check15b102.entries ++ Check15b103.entries ++ Check15b104.entries ++ Check15b105.entries ++ Check15b106.entries ++ Check15b107.entries ++ Check15b108.entries ++ Check15b109.entries ++ Check15b110.entries ++ Check15b111.entries ++ Check15b112.entries ++ Check15b113.entries ++ Check15b114.entries ++ Check15b115.entries ++ Check15b116.entries ++ Check15b117.entries ++ Check15b118.entries ++ Check15b119.entries ++ Check15b120.entries ++ Check15b121.entries ++ Check15b122.entries ++ Check15b123.entries ++ Check15b124.entries ++ Check15b125.entries ++ Check15b126.entries ++ Check15b127.entries ++ Check15b128.entries ++ Check15b129.entries ++ Check15b130.entries ++ Check15b131.entries ++ Check15b132.entries ++ Check15b133.entries ++ Check15b134.entries
theorem classified : Safe Extra.Classified cleared15 := join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (Check15b0.checked) Check15b1.checked) Check15b2.checked) Check15b3.checked) Check15b4.checked) Check15b5.checked) Check15b6.checked) Check15b7.checked) Check15b8.checked) Check15b9.checked) Check15b10.checked) Check15b11.checked) Check15b12.checked) Check15b13.checked) Check15b14.checked) Check15b15.checked) Check15b16.checked) Check15b17.checked) Check15b18.checked) Check15b19.checked) Check15b20.checked) Check15b21.checked) Check15b22.checked) Check15b23.checked) Check15b24.checked) Check15b25.checked) Check15b26.checked) Check15b27.checked) Check15b28.checked) Check15b29.checked) Check15b30.checked) Check15b31.checked) Check15b32.checked) Check15b33.checked) Check15b34.checked) Check15b35.checked) Check15b36.checked) Check15b37.checked) Check15b38.checked) Check15b39.checked) Check15b40.checked) Check15b41.checked) Check15b42.checked) Check15b43.checked) Check15b44.checked) Check15b45.checked) Check15b46.checked) Check15b47.checked) Check15b48.checked) Check15b49.checked) Check15b50.checked) Check15b51.checked) Check15b52.checked) Check15b53.checked) Check15b54.checked) Check15b55.checked) Check15b56.checked) Check15b57.checked) Check15b58.checked) Check15b59.checked) Check15b60.checked) Check15b61.checked) Check15b62.checked) Check15b63.checked) Check15b64.checked) Check15b65.checked) Check15b66.checked) Check15b67.checked) Check15b68.checked) Check15b69.checked) Check15b70.checked) Check15b71.checked) Check15b72.checked) Check15b73.checked) Check15b74.checked) Check15b75.checked) Check15b76.checked) Check15b77.checked) Check15b78.checked) Check15b79.checked) Check15b80.checked) Check15b81.checked) Check15b82.checked) Check15b83.checked) Check15b84.checked) Check15b85.checked) Check15b86.checked) Check15b87.checked) Check15b88.checked) Check15b89.checked) Check15b90.checked) Check15b91.checked) Check15b92.checked) Check15b93.checked) Check15b94.checked) Check15b95.checked) Check15b96.checked) Check15b97.checked) Check15b98.checked) Check15b99.checked) Check15b100.checked) Check15b101.checked) Check15b102.checked) Check15b103.checked) Check15b104.checked) Check15b105.checked) Check15b106.checked) Check15b107.checked) Check15b108.checked) Check15b109.checked) Check15b110.checked) Check15b111.checked) Check15b112.checked) Check15b113.checked) Check15b114.checked) Check15b115.checked) Check15b116.checked) Check15b117.checked) Check15b118.checked) Check15b119.checked) Check15b120.checked) Check15b121.checked) Check15b122.checked) Check15b123.checked) Check15b124.checked) Check15b125.checked) Check15b126.checked) Check15b127.checked) Check15b128.checked) Check15b129.checked) Check15b130.checked) Check15b131.checked) Check15b132.checked) Check15b133.checked) Check15b134.checked
theorem safe15 : Safe (Certify.Good 15) cleared15 := fun n h => Extra.clear (classified n h)
theorem end15 : upper15 ∈ failures 15 := by
  exact nextWitness
def MoreCoverage : Prop := ∀ n ∈ failures 14, N < n → n < upper15 → n ∈ cleared15
theorem minimum15 (old : Census14) (more : MoreCoverage) : IsLeast (failures 15) upper15 :=
  ⟨end15, fun _ hn => extend14 old cleared15 upper15 more safe15 _ hn⟩
open Sieve.Extra
theorem fullList (old : Census14) (more : MoreCoverage) (n : ℕ)
    (hn : 1 < n) (ho : n%2=1) (hu : n < upper15) :
    ¬ Certify.Good 14 n ↔ n = N ∨ n ∈ special := by
  constructor
  · intro bad
    by_cases le : n ≤ N
    · exact Or.inl (le.eq_or_lt.resolve_right (fun lt => bad (lower14 old n hn lt ho)))
    have m := more n ⟨hn,ho,bad⟩ (by omega) hu
    exact Or.inr (((classified n m).resolve_left bad).2)
  · rintro (rfl | h)
    · exact endpoint14.1
    · exact allBad n h

def failsZero (n : ℕ) := n ∈ failures 14 ∧ ¬ Squarefree (n - 2^0)
theorem notPrimeN : ¬ Nat.Prime N := comp 42437 (by decide +kernel)

theorem minimumZero (old : Census14) (more : MoreCoverage) :
    IsLeast {n | failsZero n} 283730850597604673 := by
  refine ⟨⟨⟨by decide, by decide, bad283730850597604673⟩, nozero283730850597604673⟩, ?_⟩
  intro n hn
  obtain ⟨⟨h1,ho,bad⟩,z⟩ := hn
  by_contra! lt
  have hu : n < upper15 := lt.trans (by decide)
  rcases (fullList old more n h1 ho hu).mp bad with rfl | h
  · exact z at_zero
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
#print axioms minimumZero
theorem minimumPrimePositive (old : Census14) (more : MoreCoverage) :
    IsLeast {n | Nat.Prime n ∧ n ∈ failures 14} 1412264728428917323 := by
  refine ⟨⟨pr1412264728428917323, by decide, by decide, bad1412264728428917323⟩, ?_⟩
  intro n hn
  obtain ⟨hp,h1,ho,bad⟩ := hn
  by_contra! lt
  have hu : n < upper15 := lt.trans (by decide)
  rcases (fullList old more n h1 ho hu).mp bad with rfl | h
  · exact notPrimeN hp
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite283730850597604673 hp
  · exact composite934335152568617017 hp
  · exact composite1365552753322785133 hp
  · omega
  · omega
  · omega
#print axioms minimumPrimePositive
theorem allPrimes (old : Census14) (more : MoreCoverage)
    (p : ℕ) (hp : Nat.Prime p) (hu : p < upper15) :
    ∃ i : ℕ, i ≤ 14 ∧ 2^i < p ∧ Squarefree (p-2^i) := by
  by_cases two : p = 2
  · subst p
    exact ⟨0,by decide,by decide,by norm_num⟩
  have ho := hp.eq_two_or_odd.resolve_left two
  by_cases good : Certify.Good 14 p
  · obtain ⟨i,_,hl,lt,sq⟩ := good
    exact ⟨i,hl,lt,sq⟩
  rcases (fullList old more p hp.one_lt ho hu).mp good with rfl | h
  · exact (notPrimeN hp).elim
  simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (composite283730850597604673 hp).elim
  · exact (composite934335152568617017 hp).elim
  · exact (composite1365552753322785133 hp).elim
  · exact ⟨0, by decide, by decide, zero1412264728428917323⟩
  · exact (composite1650637830497521457 hp).elim
  · exact (composite1968863020431454417 hp).elim
#print axioms allPrimes
#print axioms fullList
end Sieve.Finish
#print axioms Sieve.Finish.end15
#print axioms Sieve.Finish.minimum15
