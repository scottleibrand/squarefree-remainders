import LayerSpread

/-! Sum over geometrically increasing scales, with no smoothness
assumption and without a theorem on the number of primes. -/
namespace BinaryLayer
open Finset
open scoped Classical
noncomputable section
variable {a b d H k n r : ℕ}

def tail (a r H k n : ℕ) :=
  (layer H k).filter fun s => ∃ p : ℕ, 2^(a*r+1) ≤ p^2 ∧ p^2 ≤ n ∧ value s ≡ n [MOD p^2]

def next (a r : ℕ) := r + r/a
def cost (a : ℕ) := (2*a+1)*(a+1)

lemma overlap (blk : Block a b d) (rp : 0 < r) :
    a*next a r+1 ≤ 2*(d*r) := by
  rw [next,mul_add]
  have h := Nat.mul_le_mul_right r blk.overlap
  rw [add_mul,mul_assoc 2 d] at h
  have := Nat.mul_div_le r a
  omega

lemma part (blk : Block a b d) (rp : 0 < r) (H k n : ℕ) :
    tail a r H k n ⊆ (atypical a b r H k ∪ hitRegular a b d r H k n) ∪
      tail a (next a r) H k n := by
  intro s hs
  obtain ⟨ls,p,low,bound,e⟩ := mem_filter.mp hs
  by_cases h : regular (a*r) (b*r) s
  · rcases lt_or_ge p (2^(d*r)) with small|large
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ls,h,p,small,low,e⟩))
    have lt : 2^(a*next a r+1) ≤ p^2 := by
      calc
        _ ≤ (2:ℕ)^(2*(d*r)) := Nat.pow_le_pow_right (by decide) (overlap blk rp)
        _ = ((2:ℕ)^(d*r))^2 := by rw [mul_comm 2,pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left large _
    exact mem_union_right _ (mem_filter.mpr ⟨ls,p,lt,bound,e⟩)
  exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ls,h⟩))

lemma single_scale (blk : Block a b d) (inside : interior a b H k)
    (kh : k ≤ H) (rp : 0 < r) (le : a*r ≤ H) (n : ℕ) :
    r*(tail a r H k n).card ≤ (a+1)*H.choose k + r*(tail a (next a r) H k n).card := by
  have hp := lt_of_lt_of_le (Nat.mul_pos blk.width rp) le
  have ct := (card_le_card (part blk rp H k n)).trans (card_union_le ..)
  have first := rare inside kh le rp hp
  have sec := (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=r)).le).trans
    (typical blk le k n)
  refine (Nat.mul_le_mul_left r ct).trans ?_
  rw [mul_add,add_mul,one_mul]
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left r (card_union_le ..)).trans
    (by rw [mul_add];exact Nat.add_le_add first sec)) _

lemma scale_cost (ap : 0 < a) (ar : a ≤ r) :
    next a r * (a+1) + r*cost a ≤ next a r * cost a := by
  have qp : 1 ≤ r/a := (Nat.le_div_iff_mul_le ap).mpr (by simpa)
  have q : r < (r/a+1)*a := (Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self _)
  have t : next a r ≤ (r/a)*(2*a+1) := by
    unfold next
    have le := Nat.mul_le_mul_right a (show r/a+1 ≤ (r/a)*2 by omega)
    rw [mul_add,mul_one,← mul_assoc]
    omega
  have val := Nat.mul_le_mul_right (a+1) t
  unfold cost next at *
  rw [add_mul]
  linarith only [val]

lemma combine {x y N : ℕ} (ap : 0 < a) (ar : a ≤ r)
    (now : r*x ≤ (a+1)*N + r*y) (later : next a r * y ≤ cost a * N) :
    r*x ≤ cost a * N := by
  have np : 0 < next a r := ap.trans_le (ar.trans (Nat.le_add_right ..))
  apply Nat.le_of_mul_le_mul_left _ np
  calc
    _ ≤ next a r * ((a+1)*N + r*y) := Nat.mul_le_mul_left _ now
    _ = next a r * (a+1)*N + r*(next a r*y) := by ring
    _ ≤ next a r * (a+1)*N + r*(cost a*N) := Nat.add_le_add_left (Nat.mul_le_mul_left r later) _
    _ = (next a r * (a+1) + r*cost a)*N := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right N (scale_cost ap ar)

theorem tail_cost {r : ℕ} (blk : Block a b d) (inside : interior a b H k) (kh : k ≤ H)
    (small : n < 2^(H+1)) (ar : a ≤ r) :
    r*(tail a r H k n).card ≤ cost a * H.choose k := by
  by_cases le : a*r ≤ H
  · have rp := blk.width.trans_le ar
    have gt : r < next a r := Nat.lt_add_of_pos_right ((Nat.le_div_iff_mul_le blk.width).mpr
      (by simpa))
    exact combine blk.width ar (single_scale blk inside kh rp le n)
      (tail_cost (r:=next a r) blk inside kh small (ar.trans gt.le))
  have empty : tail a r H k n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨_,_,lo,hi,_⟩ := mem_filter.mp hs
    exact small.not_ge ((Nat.pow_le_pow_right (by decide) (by omega : H+1 ≤ a*r+1)).trans
      (lo.trans hi))
  rw [empty,card_empty,mul_zero]
  exact Nat.zero_le _
termination_by H+1-r
decreasing_by
  have t := Nat.mul_le_mul_right r blk.width
  change 1*r ≤ a*r at t
  rw [one_mul] at t
  omega

#print axioms tail_cost
end
end BinaryLayer
