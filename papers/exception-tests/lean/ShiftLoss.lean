import ShiftBurst
import TripleRate

/-! Total loss from large prime-square witnesses over the entire
range of legal exponents. The last block may be incomplete. -/
namespace ShiftGap.Rankin.Full
open Finset Branch PairBound Triple Triple.Scaled Filter Real
open scoped Classical
noncomputable section

variable {R n k j L : ℕ} {A : Finset ℕ}

def excess (k R n : ℕ) := ∃ z < 709*k, 298*k < (danger k R z n).card

def lost (k R n : ℕ) := (range (length n)).filter (fun i =>
  ∃ q, q.Prime ∧ R^(137*k) < q ∧ obstructs powers n q i)

theorem excess_bound (s : Deck k j R) (size : ∀ n ∈ A, n ≤ R^(709*k))
    (bad : ∀ n ∈ A, excess k R n) : A.card ≤ R^(423*k+37) := by
  unfold excess at bad
  choose! f mem ok using bad
  obtain ⟨l,e,w⟩ := s.setup
  have h := w.index_bound
  have rp := s.big
  have d : 709*k ≤ R^2 := by
    rw [sq]
    have v := Nat.mul_le_mul_right R (show 2 ≤ R by omega)
    omega
  have maps (n) (hn : n ∈ A) : f n ∈ range (709*k) := mem_range.mpr (mem n hn)
  apply (card_le_mul_card_image_of_maps_to maps (R^(423*k+35)) ?_).trans
  · rw [card_range]
    exact (Nat.mul_le_mul_left _ d).trans_eq (by rw [← pow_add])
  intro z hz
  apply Scaled.burst s (mem_range.mp hz).le (fun n hn => size n (mem_filter.mp hn).1)
  intro n hn
  rw [← (mem_filter.mp hn).2]
  exact ok n (mem_filter.mp hn).1

lemma part {i : ℕ} : powers i = (2^j)^(i/j)*powers (i%j) := by
  unfold powers
  rw [← pow_mul,← pow_add,show j*(i/j)+(1+i%j)=1+i by have := Nat.mod_add_div i j;omega]

theorem lost_bound (jp : 0 < j) (hi : length n ≤ j*(709*k)) (no : ¬excess k (2^j) n) :
    (lost k (2^j) n).card ≤ (298*k)*(709*k) := by
  let B := lost k (2^j) n
  let idx (i : ℕ) := i/j
  have maps (i) (h : i ∈ B) : idx i ∈ range (709*k) := by
    apply mem_range.mpr
    unfold idx
    rw [Nat.div_lt_iff_lt_mul jp,mul_comm]
    exact (mem_range.mp (mem_filter.mp h).1).trans_le hi
  apply (card_le_mul_card_image_of_maps_to maps (298*k) ?_).trans_eq
  · rw [card_range]
  intro z hz
  have bd : (danger k (2^j) z n).card ≤ 298*k :=
    le_of_not_gt (fun e => no ⟨z,mem_range.mp hz,e⟩)
  apply le_trans _ bd
  apply card_le_card_of_injOn (fun i => powers (i%j))
  · intro i h
    obtain ⟨u,eq⟩ := mem_filter.mp h
    obtain ⟨r,q,pr,lo,t⟩ := mem_filter.mp u
    have lim : powers (i%j) ≤ 2^j := Nat.pow_le_pow_right (by decide)
      (by have := Nat.mod_lt i jp;omega : 1+i%j ≤ j)
    have e : (2^j)^z*powers (i%j) = powers i := by rw [← eq];exact part.symm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,lim⟩,by rw [e];exact legal (mem_range.mp r),
      q,pr,lo,by rw [e];exact t⟩
  intro i h m u eq
  have c : i/j = m/j := (mem_filter.mp h).2.trans (mem_filter.mp u).2.symm
  have d := powers_inj j (mem_range.mpr (Nat.mod_lt i jp)) (mem_range.mpr (Nat.mod_lt m jp)) eq
  have l := Nat.mod_add_div i j
  rw [c,d] at l
  exact l.symm.trans (Nat.mod_add_div m j)

end
end ShiftGap.Rankin.Full
