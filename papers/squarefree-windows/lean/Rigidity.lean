import Capacity

namespace Rigid
open Finset ShiftGap ShiftGap.Fresh
open scoped Classical
noncomputable section
variable {s : Finset ℕ} {q b n p i : ℕ}

abbrev window := SquareCost.window 60
abbrev bonus := SquareCost.bonus 60
lemma cap (hq : Allowed q) (b n : ℕ) :
    (window b n q).card ≤ 1 + bonus q := SquareCost.cap (by decide) hq b n

lemma total (s : Finset ℕ) : ∑ q ∈ s, bonus q ≤ 13 := by
  have h := SquareCost.total (by decide : 60 ≤ 66) s
  rw [SquareCost.sumBonus] at h
  exact h

/-- Tightness forces every prime to use every available occurrence. -/
theorem saturated (hs : ∀ p ∈ s, Allowed p) (small : s.card ≤ 47)
    (cover : ∀ i < 60, Blocks s n (1+i)) (mem : p ∈ s) :
    (window 1 n p).card = 1 + bonus p := by
  have sub : range 60 ⊆ s.biUnion (window 1 n) := by
    intro j hj
    obtain ⟨q,hq,t⟩ := cover j (mem_range.mp hj)
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hj,t⟩⟩
  have cnt := (card_le_card sub).trans card_biUnion_le
  rw [card_range] at cnt
  by_contra ne
  have lt : ∑ q ∈ s, (window 1 n q).card < ∑ q ∈ s, (1+bonus q) :=
    sum_lt_sum (fun q h => cap (hs q h) 1 n) ⟨p,mem,lt_of_le_of_ne (cap (hs p mem) 1 n) ne⟩
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at lt
  have := total s
  omega

/-- A prime achieving capacity in the first 60 positions can hit one of
the next two only when the period fits one more repetition by then. -/
lemma only_small (hp : Allowed p) (sat : (window 1 n p).card = 1 + bonus p)
    (lo : 60 ≤ i) (hi : i ≤ 61) (hit : Hit p n (1+i)) : p = 3 ∨ p = 5 := by
  by_contra! no
  have key : ∀ j ∈ window 1 n p, space p ∣ i-j ∧ j < 60 := by
    intro j hj
    obtain ⟨mem,t⟩ := mem_filter.mp hj
    have lt := mem_range.mp mem
    exact ⟨distance hp (by omega) (by omega) t hit,lt⟩
  by_cases seven : p = 7
  · subst p
    have sub : window 1 n 7 ⊆ {i-42,i-21} := by
      intro j hj
      obtain ⟨d,l⟩ := key j hj
      change 21 ∣ i-j at d
      simp only [mem_insert,mem_singleton]
      omega
    have lim := (card_le_card sub).trans (card_insert_le ..)
    rw [card_singleton] at lim
    change (window 1 n 7).card = 1 + 2 at sat
    omega
  have big : 61 < space p := by unfold space; split_ifs <;> omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (window 1 n p).card by omega)
  obtain ⟨d,lt⟩ := key j hj
  have := Nat.le_of_dvd (by omega : 0 < i-j) d
  omega

theorem rigid (hs : ∀ p ∈ s, Allowed p) (small : s.card ≤ 47)
    (cover : ∀ i < 62, Blocks s n (1+i)) :
    n % 225 = 29 ∨ n % 225 = 202 := by
  have one (j : ℕ) (lo : 60 ≤ j) (hi : j ≤ 61) :
      Hit 3 n (1+j) ∨ Hit 5 n (1+j) := by
    obtain ⟨p,mem,h⟩ := cover j (by omega)
    have sat := saturated hs small (n:=n) (fun t lt => cover t (by omega)) mem
    rcases only_small (hs p mem) sat lo hi h with rfl|rfl
    · exact Or.inl h
    exact Or.inr h
  have a := one 60 (by decide) (by decide)
  have b := one 61 (by decide) (by decide)
  unfold Hit Nat.ModEq at a b
  norm_num at a b
  omega


#print axioms rigid
end
end Rigid
