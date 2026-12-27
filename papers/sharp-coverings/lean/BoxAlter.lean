import BoxCommon

namespace Protected
open Finset
noncomputable section

/-- Choose a second string and change every digit where there is a choice. -/
theorem alter {p : ℕ} {A : Axis} (ha : Legal A p) (n x : ℕ) :
    ∃ y, clean A p n y ∧ ∀ i < n, digit p i x = digit p i y → p-1 ≤ (A.bans i).card := by
  induction n with
  | zero => exact ⟨0, by simp [clean], by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,c⟩ := ih
    have choice : ∃ r ∈ allowed A p n, digit p n x = r → p-1 ≤ (A.bans n).card := by
      by_cases short : p-1 ≤ (A.bans n).card
      · obtain ⟨r,h⟩ := allowed_nonempty ha n
        exact ⟨r,h,fun _ => short⟩
      by_contra! b
      have z := (card_le_one (s := allowed A p n)).mpr (fun i hi j hj =>
        (b i hi).1.symm.trans (b j hj).1)
      rw [allowed_card ha] at z
      omega
    obtain ⟨r,hr,h⟩ := choice
    refine ⟨_,paste_clean hr hy,fun i hi => ?_⟩
    by_cases e : i = n
    · rw [e,paste_digit (mem_range.mp (mem_sdiff.mp hr).1)]
      exact h
    have u : i < n := by omega
    rw [digit_eq u (paste_mod ..)]
    exact c i u

lemma forced_cost {p : ℕ} {A : Axis} (ha : Legal A p) (n x : ℕ) :
    ∃ y, clean A p n y ∧
      ∀ k ≤ n, x ≡ y [MOD p^k] → (p-1)*k ≤ A.cost := by
  obtain ⟨y,hy,h⟩ := alter ha n x
  refine ⟨y,hy,fun k hk g => ?_⟩
  calc
    _ = ∑ _i ∈ range k, (p-1) := by simp [mul_comm]
    _ ≤ ∑ i ∈ range k, (A.bans i).card :=
      sum_le_sum fun i hi => h i ((mem_range.mp hi).trans_le hk) (digit_eq (mem_range.mp hi) g)
    _ ≤ A.cost := ha.2 k

/-- Freeze the binary string separately. This is the freedom left at odd primes. -/
theorem alternate {x n : ℕ} {M : Finset Mark} (ms : ∀ m ∈ M, Mark.safe m x) :
    ∃ y : Point, ∀ p ∈ past n, clean (marks M p) p n (y p) ∧
      ∀ k ≤ n, x ≡ y p [MOD p^k] → (p-1)*k ≤ (atPrime M p).card := by
  have g (p : ℕ) (hp : p ∈ past n) := forced_cost (marks_legal ms (in_past.mp hp).2) n x
  choose! y h using g
  exact ⟨y,h⟩

lemma realize (n : ℕ) (y : Point) (c : ℕ) :
    ∃ z : ℕ, z ≡ c [MOD 2^n] ∧ ∀ p ∈ past n, p ≠ 2 → z ≡ y p [MOD p^n] := by
  let T := insert 2 (past n)
  have prime (p) (hp : p ∈ T) : Nat.Prime p := by
    rcases mem_insert.mp hp with rfl|hp
    · exact Nat.prime_two
    exact (in_past.mp hp).2
  obtain ⟨z,eq⟩ := Nat.chineseRemainderOfFinset (Function.update y 2 c) (fun p => p^n) T
    (fun p hp => pow_ne_zero _ (prime p hp).ne_zero)
    (fun p hp q hq ne => ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne).pow n n)
  exact ⟨z, by simpa using eq 2 (mem_insert_self ..),fun p hp ne => by
    simpa [ne] using eq p (mem_insert_of_mem hp)⟩

#print axioms alternate
end
end Protected
